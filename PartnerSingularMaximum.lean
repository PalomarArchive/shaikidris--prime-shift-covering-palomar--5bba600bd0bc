module
public import PrimeShifts.SingularMomentSmallPrimes
public import ShiftPNT.IEANTN.Mertens
@[expose] public section

/-!
# A uniform singular factor bound from the existing moments

Use the integer moment just above 3L+8 for every displacement
up to exp(3L). This costs a constant when taking the root.
-/

namespace PrimeShifts
open Finset Real

theorem partner_singular_maximum :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 10 ≤ L → ∀ n : ℕ, 0 < n → (n:ℝ) ≤ exp (3*L) →
      singularFactor n ≤ B * log L := by
  obtain ⟨C,hM⟩ := prime_reciprocal_input_of_mertens_bound Mertens.sum_prime_div_eq_log_log
  refine ⟨2 * exp 1 * exp (C+6),by positivity,?_⟩
  intro L hL n hn hn'
  let t := ⌈3*L + 8⌉₊
  have hlo : 3*L + 8 ≤ (t:ℝ) := Nat.le_ceil _
  have hhi : (t:ℝ) < 3*L+8+1 := Nat.ceil_lt_add_one (by linarith)
  have ht : 2 ≤ t := by exact_mod_cast (show (2:ℝ) ≤ t by linarith)
  have ht0 : t ≠ 0 := by omega
  have hl : 0 < L := by linarith
  have hlog : log ((t:ℝ)+1) ≤ 2*log L := by
    have h := log_le_log (by positivity : 0 < (t:ℝ)+1)
      (by nlinarith [sq_nonneg (L-4)] : (t:ℝ)+1 ≤ L^2)
    rw [log_pow] at h
    simpa using h
  have hmass : (n:ℝ) * exp 8 ≤ exp 1 ^ t := by
    rw [← exp_nat_mul, mul_one]
    refine (mul_le_mul_of_nonneg_right hn' (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    exact hlo
  have hs := singular_moment_log_of_reciprocal C hM n t ht
  have hp : singularFactor n ^ t ≤ ∑ i ∈ Icc 1 n, singularFactor i ^ t :=
    single_le_sum (f := fun i => singularFactor i ^ t)
      (fun i _ => pow_nonneg (singularFactor_pos i).le t) (mem_Icc.mpr ⟨hn,le_rfl⟩)
  have hlog0 : 0 ≤ log ((t:ℝ)+1) := log_nonneg (by linarith)
  have hlogL : 0 < log L := log_pos (by linarith)
  have hbound : (exp (C+6) * log (t+1))^t ≤ (exp (C+6)*(2*log L))^t := by
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hlog (exp_pos _).le) _
  apply (pow_le_pow_iff_left₀ (singularFactor_pos _).le (by positivity) ht0).mp
  refine (hp.trans hs).trans ?_
  calc
    _ = (n*exp 8) * (exp (C+6) * log (t+1))^t := by ring
    _ ≤ exp 1 ^ t * (exp (C+6)*(2*log L))^t :=
      mul_le_mul hmass hbound (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

end PrimeShifts
