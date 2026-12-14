module
public import ConditionedPaperSecondMoment
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- A single saving at the largest fixed moment order supplies every lower
order used in the second-moment expansion. -/
theorem conditioned_mangoldt_saving_all_orders (M : ℕ) (S Y : ℝ → ℝ)
    (hS : ∀ᶠ L : ℝ in atTop, 0 ≤ S L) (hY : ∀ᶠ L : ℝ in atTop, 0 < Y L)
    (hmax : Tendsto (fun L : ℝ => (S L / Y L) *
      L^(2*((M+M)+5)+3+⌈((2:ℝ)^(M+M))^2⌉₊)) atTop (𝓝 0)) :
    ∀ s ≤ M+M, Tendsto (fun L : ℝ => (S L / Y L) *
      L^(2*(s+5)+3+⌈((2:ℝ)^s)^2⌉₊)) atTop (𝓝 0) := by
  intro s hs
  have hpow : (2:ℝ)^s ≤ (2:ℝ)^(M+M) := pow_le_pow_right₀ (by norm_num) hs
  have hsq : ((2:ℝ)^s)^2 ≤ ((2:ℝ)^(M+M))^2 := pow_le_pow_left₀ (by positivity) hpow 2
  have hceil : ⌈((2:ℝ)^s)^2⌉₊ ≤ ⌈((2:ℝ)^(M+M))^2⌉₊ := Nat.ceil_mono hsq
  have hexp : 2*(s+5)+3+⌈((2:ℝ)^s)^2⌉₊ ≤
      2*((M+M)+5)+3+⌈((2:ℝ)^(M+M))^2⌉₊ := by omega
  apply squeeze_zero' ?_ ?_ hmax
  · filter_upwards [hS,hY,eventually_ge_atTop (0:ℝ)] with L hs' hy hL
    exact mul_nonneg (div_nonneg hs' hy.le) (pow_nonneg hL _)
  · filter_upwards [hS,hY,eventually_ge_atTop (1:ℝ)] with L hs' hy hL
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hexp) (div_nonneg hs' hy.le)

/-- A quadratic-bounded integer shift cannot cancel a source prime on either
real paper block once L is sufficiently large. -/
theorem paper_blocks_shift_targets_nonzero (θ : ℝ) (J : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hD : ∀ᶠ L : ℝ in atTop, (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ J L, |a| ≤ D L) :
    ∀ᶠ L : ℝ in atTop,
      (∀ n ∈ primesInBlock (Real.exp L) (Real.exp (θ*L)), ∀ a ∈ J L, (n:ℤ)+a ≠ 0) ∧
      (∀ n ∈ primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2), ∀ a ∈ J L, (n:ℤ)+a ≠ 0) := by
  filter_upwards [hD,(Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℝ)] with L hD hexp hL
  have hLpos : 0 < L := by linarith
  have hLsq : L^2 < Real.exp L := by
    have hh : 2 ≤ Real.exp L / L^2 := hexp
    have hh' := (le_div_iff₀ (pow_pos hLpos 2)).mp hh
    nlinarith [sq_pos_of_pos hLpos]
  have htarget (n : ℕ) (hn : Real.exp L ≤ (n:ℝ)) (a : ℤ) (ha : a ∈ J L) : (n:ℤ)+a ≠ 0 := by
    have hDlt : (D L:ℝ) < n := lt_of_le_of_lt hD.1 (lt_of_lt_of_le hLsq hn)
    have hDint : D L < (n:ℤ) := by exact_mod_cast hDlt
    have ha' := (abs_le.mp (hD.2 a ha)).1
    omega
  constructor
  · intro n hn a ha
    exact htarget n ((prime_in_real_block_bounds _ _ (Real.exp_pos _).le (Real.exp_pos _).le n hn).2.1) a ha
  · intro n hn a ha
    have hlo := (prime_in_real_block_bounds _ _ (by positivity) (by positivity) n hn).2.1
    exact htarget n (by have := Real.exp_pos (θ*L); linarith) a ha

#print axioms conditioned_mangoldt_saving_all_orders
#print axioms paper_blocks_shift_targets_nonzero
end PrimeShifts
