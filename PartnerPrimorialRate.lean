module
public import PNTPrimorialRatio
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

/-!
# The rate of a primorial pool with deletions

An upper bound is enough for the concentration losses. Every positive
divisor of any primorial up to exp L is permitted, so deleting the
possible exceptional prime needs no special rule here.
-/

namespace PrimeShifts
open Real Filter Finset
open scoped Topology

private theorem partner_large_primorial :
    ∀ᶠ L : ℝ in atTop, exp L < (primorial ⌊L^2⌋₊:ℝ) := by
  have hl : Tendsto (fun L : ℝ => log L/L) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop (10:ℝ),
    hl.eventually (gt_mem_nhds (show (0:ℝ) < 1/16 by norm_num))] with L hL h
  have h0 : 0 < L := by linarith
  have h1 : 1 ≤ L^2 := by nlinarith
  have h2 : L^2+2 ≤ L^3 := by nlinarith [mul_le_mul_of_nonneg_left hL.le (sq_nonneg L)]
  have h3 := log_le_log (show 0 < L^2+2 by positivity) h2
  rw [log_pow] at h3
  have hc := Chebyshev.theta_ge' h1
  rw [Chebyshev.theta_eq_log_primorial, sqrt_sq h0.le, log_pow] at hc
  push_cast at h3 hc
  have h4 := (div_lt_iff₀ h0).mp h
  refine lt_of_lt_of_eq (exp_lt_exp.mpr ?_) (exp_log
    (show 0 < (primorial ⌊L^2⌋₊:ℝ) by exact_mod_cast primorial_pos _))
  have h5 : (1/2:ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith only [hc,h3,h4,mul_le_mul_of_nonneg_left h4.le h0.le,
    mul_le_mul_of_nonneg_left h5 (sub_nonneg.mpr h1),hL,sq_nonneg (L-5)]

private theorem partner_totient_dvd (w n : ℕ) (hw : 0 < w) (hd : w ∣ primorial n) :
    (w:ℝ)/w.totient ≤ (primorial n:ℝ)/(primorial n).totient := by
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  have hn' : 0 < (primorial n:ℝ) := by exact_mod_cast primorial_pos n
  have hwφ : 0 < (w.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hw
  have hnφ : 0 < ((primorial n).totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (primorial_pos n)
  have hprod : (w.totient:ℝ) = w * ∏ p ∈ w.primeFactors, (1-(1:ℝ)/p) := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors w)
    push_cast at h
    simpa only [one_div] using h
  have hsub := Nat.primeFactors_mono hd (primorial_ne_zero n)
  rw [primeFactors_primorial] at hsub
  have h : ((primorial n).totient:ℝ)/primorial n ≤ (w.totient:ℝ)/w := by
    rw [primorial_totient_div, hprod, mul_comm (w:ℝ), mul_div_cancel_right₀ _ hw'.ne']
    apply prod_le_prod_of_subset_of_le_one₀ hsub
    · intro p hp
      have hp' : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
      exact sub_nonneg.mpr (div_le_self (by norm_num) hp')
    · intro p _ _
      exact sub_le_self _ (by positivity)
  rw [div_le_div_iff₀ hn' hw'] at h
  rw [div_le_div_iff₀ hwφ hnφ]
  simpa only [mul_comm] using h

noncomputable def partnerBaseRate (L : ℝ) (w : ℕ) := (w:ℝ) / w.totient / L

theorem partner_primorial_rates :
    ∃ Γ : ℝ, ∀ᶠ L : ℝ in atTop, ∀ n w : ℕ, (primorial n:ℝ) ≤ exp L →
      0 < w → w ∣ primorial n →
      1 ≤ partnerBaseRate L w * L ∧ partnerBaseRate L w * L ≤ Γ*log L := by
  obtain ⟨C,hC,h⟩ := primorial_over_totient_asymptotic.isBigO.exists_pos
  refine ⟨C * (exp eulerMascheroniConstant * 2),?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),partner_large_primorial,
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).eventually h.bound] with L hL hp hm
  intro n w hn hw hd
  have hlt : primorial n < primorial ⌊L^2⌋₊ := by exact_mod_cast hn.trans_lt hp
  have hn' : n ≤ ⌊L^2⌋₊ := le_of_not_gt fun hg => hlt.not_ge (primorial_mono hg.le)
  have hl : 0 < L := by linarith
  have hwφ : 0 < (w.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hw
  rw [partnerBaseRate, div_mul_cancel₀ _ hl.ne']
  constructor
  · exact (one_le_div hwφ).mpr (by exact_mod_cast Nat.totient_le w)
  refine (partner_totient_dvd w _ hw (dvd_trans hd (primorial_dvd_primorial hn'))).trans ?_
  rw [Real.norm_eq_abs,Real.norm_eq_abs,log_pow,
    abs_of_nonneg (by positivity), abs_of_nonneg (by have := log_pos hL; positivity)] at hm
  push_cast at hm
  exact hm.trans (le_of_eq (by ring))

end PrimeShifts
