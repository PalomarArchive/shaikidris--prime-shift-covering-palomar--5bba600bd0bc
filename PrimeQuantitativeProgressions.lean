module
public import PrimeQuantitativeCover
public import CompleteShiftGRH
public import PrimeRHBlockMass

@[expose] public section

/-! # Uniform forward partner supply on the three-quarter block -/

namespace PrimeShifts

open Finset Filter Real Asymptotics
open scoped Topology Classical

/-- The last multiple of the modulus in the prescribed integer radius. -/
noncomputable def quantitativeSpan (X β : ℝ) (w : ℕ) : ℕ :=
  (⌊X^β⌋₊ / w) * w

/-- Retain precisely the prime starts for which the whole forward window
stays inside the prescribed block. -/
noncomputable def quantitativeInterior (X β : ℝ) (w : ℕ) : Finset ℕ :=
  (partnerBlock X).filter fun p => p + quantitativeSpan X β w ≤ ⌊X+X^(3/4:ℝ)⌋₊

private theorem quantitative_prefix_add_window (X β : ℝ) (w p : ℕ)
    (hp : p ∈ partnerBlock X)
    (hr : p + quantitativeSpan X β w ≤ ⌊X+X^(3/4:ℝ)⌋₊) :
    primeClassPrefix w p p +
      (partnerWindow (partnerBlock X) w (⌊X^β⌋₊/w) (p%w) p).card =
      primeClassPrefix w p (p+quantitativeSpan X β w) := by
  let f (q : ℕ) := q.Prime ∧ (w:ℤ) ∣ (q:ℤ) - p
  have hp₀ := (mem_Ioc.mp (mem_filter.mp hp).1).1
  have he : partnerWindow (partnerBlock X) w (⌊X^β⌋₊/w) (p%w) p =
      (Ioc p (p+quantitativeSpan X β w)).filter f := by
    ext q
    simp only [partnerWindow, partnerBlock, primesInBlock, mem_filter, mem_Ioc, f,
      quantitativeSpan]
    exact ⟨fun ⟨⟨_,hprime⟩,ha,hb,hc⟩ =>
      ⟨⟨hb,hc⟩,hprime,Nat.modEq_iff_dvd.mp ha.symm⟩,
      fun ⟨⟨hb,hc⟩,hprime,ha⟩ =>
        ⟨⟨⟨hp₀.trans hb,hc.trans hr⟩,hprime⟩,(Nat.modEq_iff_dvd.mpr ha).symm,hb,hc⟩⟩
  rw [he]
  have hd : Disjoint ((Iic p).filter f) ((Ioc p (p+quantitativeSpan X β w)).filter f) := by
    rw [disjoint_left]
    intro q hq hq'
    exact (not_lt_of_ge (mem_Iic.mp (mem_filter.mp hq).1))
      (mem_Ioc.mp (mem_filter.mp hq').1).1
  unfold primeClassPrefix
  rw [← card_union_of_disjoint hd, ← filter_union, Iic_union_Ioc_eq_Iic (Nat.le_add_right _ _)]

/-- A two-endpoint progression estimate gives a lower bound for the
actual one-shift success probability on every interior source. -/
theorem quantitative_rate_of_progressions (X β B E δ : ℝ) (w p : ℕ)
    (hx : 2 ≤ X) (hw : 0 < w) (hwx : (w:ℝ) ≤ X) (hm : 0 < ⌊X^β⌋₊/w)
    (hp : p ∈ quantitativeInterior X β w) (_hδ : 0 ≤ δ)
    (herr : ∀ n : ℕ, n.Coprime w → ∀ z : ℝ, X ≤ z → z ≤ 2*X →
      |(primeClassPrefix w n ⌊z⌋₊:ℝ) - progressionMain w B z| ≤ E)
    (habsorb : 2*E ≤ δ * (quantitativeSpan X β w:ℝ) / log (2*X) / w.totient) :
    (1-δ) * ((w:ℝ) / w.totient / log (2*X)) ≤
      partnerRate (partnerBlock X) (partnerProgressionPool X β w) p := by
  let M := ⌊X^β⌋₊/w
  let r := p+quantitativeSpan X β w
  let W := partnerWindow (partnerBlock X) w M (p%w) p
  have hhl : X < (p:ℝ) := (Nat.floor_lt (by linarith : 0 ≤ X)).mp
    (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have hrr : (r:ℝ) ≤ 2*X := by
    have hh : (r:ℝ) ≤ X+X^(3/4:ℝ) := (Nat.cast_le.mpr (mem_filter.mp hp).2).trans
      (Nat.floor_le (by positivity))
    have hy : X^(3/4:ℝ) ≤ X :=
      (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) (by norm_num)).trans_eq (rpow_one _)
    linarith
  have hpr : (p:ℝ) ≤ r := Nat.cast_le.mpr (Nat.le_add_right _ _)
  have hcop : p.Coprime w := (mem_filter.mp (mem_filter.mp hp).1).2.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hw (by exact_mod_cast hwx.trans_lt hhl))
  have hlow := (abs_le.mp (herr p hcop p hhl.le (hpr.trans hrr))).2
  have hhigh := (abs_le.mp (herr p hcop r (hhl.le.trans hpr) hrr)).1
  rw [Nat.floor_natCast] at hlow hhigh
  have hslope := (progressionMain_bounds w B X p r (hx.trans hhl.le) hpr hrr).1
  have hsplit : (primeClassPrefix w p p:ℝ) + (W.card:ℝ) = primeClassPrefix w p r := by
    exact_mod_cast quantitative_prefix_add_window X β w p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have hrlen : (r:ℝ) - p = (quantitativeSpan X β w:ℝ) := by dsimp only [r]; push_cast; ring
  rw [hrlen] at hslope
  have hbound : (1-δ)*((quantitativeSpan X β w:ℝ) / log (2*X) / w.totient) ≤ W.card := by
    rw [mul_div_assoc, mul_div_assoc] at habsorb
    linarith only [hslope,hlow,hhigh,hsplit,habsorb]
  have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  rw [partnerRate,partnerProgressionPool_card X β w hw,
    ← partner_window_card _ _ _ _ _ 0 hw,add_zero]
  change _ ≤ (W.card:ℝ)/(M:ℝ)
  apply (le_div_iff₀ hM).mpr
  refine le_trans (le_of_eq ?_) hbound
  unfold quantitativeSpan
  push_cast
  change (1-δ) * ((w:ℝ) / w.totient / log (2*X)) * (M:ℝ) = _
  ring

/-- The discarded right-end starts inject into the last H integers. -/
theorem quantitative_interior_loss (X β : ℝ) (w : ℕ) :
    ((partnerBlock X) \ quantitativeInterior X β w).card ≤ quantitativeSpan X β w := by
  let T := ⌊X+X^(3/4:ℝ)⌋₊
  let H := quantitativeSpan X β w
  have hsub : (partnerBlock X) \ quantitativeInterior X β w ⊆ Ioc (T-H) T := by
    intro p hp
    obtain ⟨hp,hb⟩ := mem_sdiff.mp hp
    have htop := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hpos := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hh : ¬ p+H ≤ T := fun h => hb (mem_filter.mpr ⟨hp,h⟩)
    apply mem_Ioc.mpr
    change p ≤ T at htop
    omega
  exact (card_le_card hsub).trans (by rw [Nat.card_Ioc]; omega)

/-- All shifts in the progression pool are positive and fit the literal
floored radius. -/
theorem quantitative_progression_pool_bounds (X β : ℝ) (w : ℕ) (hw : 0 < w) :
    ∀ h ∈ partnerProgressionPool X β w, 0 < h ∧ h ≤ ⌊X^β⌋₊ := by
  intro h hh
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  exact ⟨Nat.mul_pos (by omega) hw,(Nat.mul_le_mul_right _ hi₂).trans (Nat.div_mul_le_self _ _)⟩

end PrimeShifts
