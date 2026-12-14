module
public import PartnerWindowSupply
@[expose] public section

/-!
# Uniform cost of the exceptional sources

A single bound on the number of inaccurate windows controls both supply and the number of bad
sources. The target scale exp(-(1+C log C)v) is kept explicit.
-/

namespace PrimeShifts
open Finset Real Filter

private theorem partner_misses_small {E L t y : ℝ} (hE : 0 ≤ E) (hL : 1 ≤ L)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hy : 0 ≤ y) {z : ℝ} (hz : z ≤ 1)
    (h : E * L ≤ t * (y*z)) : E ≤ y/2 := by
  have h₁ := mul_le_mul_of_nonneg_left hL hE
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hy hz) ht
  linarith only [h,h₁,h₂,mul_le_mul_of_nonneg_right ht' hy]

private theorem partner_bad_budget {E L t Y z B N : ℝ} {w : ℕ} (hw : 0 < w)
    (hL : 1 ≤ L) (ht : 0 ≤ t) (hY : 0 ≤ Y) (hz : 0 ≤ z)
    (h : E * L ≤ t * (w.totient * Y * z))
    (hcharge : B * w ≤ E) (hP : Y / (8*L) ≤ N) :
    B ≤ 8*t*(N*z) := by
  have hl := zero_lt_one.trans_le hL
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  have hφ : (w.totient:ℝ) ≤ w := by exact_mod_cast Nat.totient_le w
  apply le_of_mul_le_mul_right _ (mul_pos hw' hl)
  have h₁ := mul_le_mul_of_nonneg_right hcharge hl.le
  have h₂ := mul_le_mul_of_nonneg_right hφ (show 0 ≤ t*Y*z by positivity)
  have h₃ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < 8*L)).mp hP)
    (show 0 ≤ t*w*z by positivity)
  linarith only [h,h₁,h₂,h₃]

noncomputable def partnerBlockMisses (X β : ℝ) (w : ℕ) :=
  partnerWindowMisses (partnerBlock X) ⌊X⌋₊ ⌊X+X^(3/4:ℝ)⌋₊ w (⌊X^β⌋₊/w) (log X)

theorem partner_supply_and_rates (X β C v t : ℝ) (w : ℕ) (hx : 1 ≤ X)
    (hl₂ : 2 ≤ log X) (hw : 0 < w) (hw' : (w:ℝ) ≤ X)
    (hm : 0 < ⌊X^β⌋₊/w) (hC : 1 ≤ C) (hv : 1 ≤ v) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (h : partnerBlockMisses X β w * log X ≤
      t * (w.totient * X^(3/4:ℝ) * exp (-((1+C*log C)*v)))) :
    let P := partnerBlock X
    let s := partnerProgressionPool X β w
    let b := partnerBaseRate (log X) w
    X^(3/4:ℝ) / (8*log X) ≤ P.card ∧
      PartnerOneSource P (partnerAccurate P s (log X) b) s C v (log X) b (8*t) 2 := by
  let Y := X ^ (3/4:ℝ)
  have hx' := zero_lt_one.trans_le hx
  have hy : 0 < Y := by unfold Y; positivity
  have hv' := zero_lt_one.trans_le hv
  have hc' := zero_lt_one.trans_le hC
  have hlg := log_nonneg hC
  have hl : 1 ≤ log X := by linarith
  have he : 0 ≤ partnerBlockMisses X β w := sum_nonneg fun _ _ => partnerWindowMiss_nonneg _ _
  have he' := partner_misses_small he hl ht ht'
    (show 0 ≤ (w.totient:ℝ)*Y by positivity) (exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (by positivity : 0 ≤ (1+C*log C)*v))) h
  have hlen : Y ≤ ((⌊X+Y⌋₊+w-⌊X⌋₊:ℕ):ℝ) := by
    rw [Nat.cast_sub (le_trans (Nat.floor_mono (le_add_of_nonneg_right hy.le))
      (Nat.le_add_right _ w)),Nat.cast_add]
    have hw₁ : 1 ≤ (w:ℝ) := by exact_mod_cast hw
    linarith only [Nat.lt_floor_add_one (X+Y),Nat.floor_le hx'.le,hw₁]
  have hp := partner_supply_from_windows _ _ _ _ _ _ _ hl₂ hw hm (partner_block_log X hx)
    hlen he'
  have hgrid (p : ℕ) (hmem : p ∈ partnerBlock X) :
      ⌊X⌋₊ < p ∧ p ≤ ⌊X+Y⌋₊ ∧ w.Coprime (p%w) := by
    obtain ⟨hi,hprime⟩ := mem_filter.mp hmem
    obtain ⟨hp₁,hp₂⟩ := mem_Ioc.mp hi
    have hlt : w < p := (Nat.le_floor hw').trans_lt hp₁
    have hc := hprime.coprime_iff_not_dvd.mpr (fun h => hlt.not_ge (Nat.le_of_dvd hw h))
    refine ⟨hp₁,hp₂,?_⟩
    rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec]
    exact hc.symm.gcd_eq_one
  have hbad := partner_window_charge X β (log X) _ _ w _ hw hm hl hgrid (partner_block_log X hx)
  refine ⟨hp,fun _ ha => (mem_filter.mp ha).1,?_,fun _ ha => (mem_filter.mp ha).2⟩
  exact partner_bad_budget hw hl ht hy.le (exp_pos _).le h hbad hp

end PrimeShifts
