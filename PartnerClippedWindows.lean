module
public import PartnerWindowMeanSquare

@[expose] public section

/-! # Clipping a complete progression window at the block endpoint

For each reduced residue class only the last H + w grid points can
lose any prime from a complete interval of length H = M w. -/

namespace PrimeShifts
open Finset Real

noncomputable def partnerFullWeight (w M a x : ℕ) : ℝ :=
  ((w.totient:ℝ) / (M*w:ℕ)) *
    ∑ n ∈ ((Ioc x (x+M*w)).filter (fun n => n % w = a)).filter Nat.Prime, log n

theorem partner_clipped_comparison (X : ℝ) (w M a x : ℕ) (hx : ⌊X⌋₊ < x) :
    let W := partnerWindowWeight (partnerBlock X) w M a x
    0 ≤ W ∧ W ≤ partnerFullWeight w M a x ∧
      (x + M*w ≤ ⌊X+X^(3/4:ℝ)⌋₊ → W = partnerFullWeight w M a x) := by
  let S := partnerWindow (partnerBlock X) w M a x
  let T := ((Ioc x (x+M*w)).filter (fun n => n % w = a)).filter Nat.Prime
  have hsub : S ⊆ T := by
    intro n hn
    simp only [S,partnerWindow,partnerBlock,primesInBlock,mem_filter,mem_Ioc] at hn
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr hn.2.2,hn.2.1⟩,hn.1.2⟩
  have hp (n : ℕ) (hn : n ∈ T) : 0 ≤ log (n:ℝ) :=
    log_nonneg (by exact_mod_cast (mem_filter.mp hn).2.one_le)
  refine ⟨mul_nonneg (by positivity) (sum_nonneg fun n hn => hp n (hsub hn)),?_,?_⟩
  · exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => hp n hn)) (by positivity)
  intro he
  have heq : S = T := by
    refine Subset.antisymm hsub ?_
    intro n hn
    simp only [T,mem_filter,mem_Ioc] at hn
    simp only [S,partnerWindow,partnerBlock,primesInBlock,mem_filter,mem_Ioc]
    exact ⟨⟨⟨hx.trans hn.1.1.1, hn.1.1.2.trans he⟩,hn.2⟩,hn.1.2,hn.1.1⟩
  unfold partnerWindowWeight partnerFullWeight
  rw [show partnerWindow (partnerBlock X) w M a x = T from heq]

/-- Uncut errors are paid in mean square. Clipping costs at most one
extra unit of squared error per boundary cell, even for one-sided loss. -/
theorem partner_clipped_energy_le (X β : ℝ) (w : ℕ) (E : ℕ → ℕ → ℝ)
    (hL : 0 < log X)
    (h : ∀ t ∈ partnerWindowGrid ⌊X⌋₊ ⌊X+X^(3/4:ℝ)⌋₊ w,
      |partnerFullWeight w (⌊X^β⌋₊/w) t.1 t.2 - 1| ≤ 1/(2*log X) + E t.1 t.2) :
    partnerTrimmedEnergy X β w ≤
      (∑ t ∈ partnerWindowGrid ⌊X⌋₊ ⌊X+X^(3/4:ℝ)⌋₊ w, (E t.1 t.2)^2) +
        (w.totient:ℝ) * (↑(⌊X^β⌋₊/w*w+w) : ℝ) := by
  let M := ⌊X^β⌋₊/w
  let hi := ⌊X+X^(3/4:ℝ)⌋₊
  let G := partnerWindowGrid ⌊X⌋₊ hi w
  have hcell (t : ℕ × ℕ) (ht : t ∈ G) :
      partnerTrimmedSquare (log X) (partnerWindowWeight (partnerBlock X) w M t.1 t.2) ≤
        (E t.1 t.2)^2 + (if hi < t.2 + M*w then 1 else 0) := by
    have hx := (mem_Ioc.mp (mem_product.mp ht).2).1
    obtain ⟨hzero,hup,heq⟩ := partner_clipped_comparison X w M t.1 t.2 hx
    have hb := abs_le.mp (h t ht)
    change -(1/(2*log X)+E t.1 t.2) ≤ partnerFullWeight w M t.1 t.2-1 ∧
      partnerFullWeight w M t.1 t.2-1 ≤ 1/(2*log X)+E t.1 t.2 at hb
    unfold partnerTrimmedSquare
    apply le_trans (pow_le_pow_left₀ (le_max_left _ _)
      (show max 0 (|partnerWindowWeight (partnerBlock X) w M t.1 t.2-1| -
        1/(2*log X)) ≤ max |E t.1 t.2| (if hi < t.2 + M*w then 1 else 0) from ?_) 2)
    · split
      · rw [max_def]
        split <;> simp [sq_abs]
        nlinarith [sq_nonneg (E t.1 t.2)]
      · simp [sq_abs]
    apply max_le ((abs_nonneg _).trans (le_max_left _ _))
    rw [sub_le_iff_le_add,abs_le]
    constructor
    · split
      · linarith only [hzero,le_max_right |E t.1 t.2| (1:ℝ),
          show (0:ℝ) ≤ 1/(2*log X) by positivity]
      · rename_i hgood
        rw [heq (le_of_not_gt hgood)]
        linarith only [hb.1, le_abs_self (E t.1 t.2),le_max_left |E t.1 t.2| (0:ℝ)]
    linarith only [hb.2,hup,le_abs_self (E t.1 t.2),
      le_max_left |E t.1 t.2| (if hi < t.2 + M*w then (1:ℝ) else 0)]
  have hc : (G.filter (fun t => hi < t.2 + M*w)).card ≤ w.totient * (M*w+w) := by
    refine (card_le_card (t := partnerWindowGrid (hi - M*w) hi w) ?_).trans ?_
    · intro t ht
      obtain ⟨hg,hb⟩ := mem_filter.mp ht
      obtain ⟨ha,hx⟩ := mem_product.mp hg
      obtain ⟨_,hu⟩ := mem_Ioc.mp hx
      exact mem_product.mpr ⟨ha,mem_Ioc.mpr ⟨by omega,hu⟩⟩
    unfold partnerWindowGrid
    rw [card_product,Nat.card_Ioc,← Nat.totient_eq_card_coprime]
    exact Nat.mul_le_mul_left _ (by omega)
  have hs := sum_le_sum hcell
  rw [sum_add_distrib,sum_boole] at hs
  refine hs.trans (add_le_add le_rfl ?_)
  exact_mod_cast hc

end PrimeShifts
