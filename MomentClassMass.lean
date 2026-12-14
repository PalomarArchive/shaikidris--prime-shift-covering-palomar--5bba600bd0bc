module
public import MomentClassContraction
public import MomentPrimeHitCancellation
public import MomentActualSecondLower
@[expose] public section
namespace PrimeShifts
open Finset

/-- The zeroth reduced-class coefficient is exactly one. -/
theorem moment_class_coefficient_zero (J : Finset ℤ) (Q : ℕ) (L : ℝ) (hL : 0 < L) :
    momentClassCoefficient J Q 0 L = 1 := by
  let W := ∏ p ∈ primeCutoff Q, p
  let d : ℝ := ∏ p ∈ primeCutoff Q, (p:ℝ) / ((p:ℝ)-1)
  have hW : 0 < W := by
    dsimp [W]
    apply Finset.prod_pos
    intro p hp
    exact ((Finset.mem_filter.mp hp).2 : p.Prime).pos
  have hd : 0 ≤ d := by
    dsimp [d]
    apply Finset.prod_nonneg
    intro p hp
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp'.one_le
    exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp1)
  exact (reduced_class_coefficients_bounds J W (d/L) hW (div_nonneg hd hL.le)).1

/-- The moment mass contains a zeroth term equal to one. -/
theorem moment_class_mass_ge_one (J : Finset ℤ) (Q M : ℕ) (L Λ : ℝ)
    (hL : 0 < L) (hΛ : 0 < Λ) :
    1 ≤ ∑ j ∈ range (M+1), momentClassCoefficient J Q j L * ((M:ℝ)/Λ)^j := by
  let C : ℝ := (J.card:ℝ) * ((∏ p ∈ primeCutoff Q, (p:ℝ)/((p:ℝ)-1))/L)
  have hn : ∀ j, 0 ≤ momentClassCoefficient J Q j L := fun j =>
    (moment_class_coefficient_size_bound J Q j L C hL le_rfl).1
  have hh := Finset.single_le_sum (f := fun j : ℕ =>
    momentClassCoefficient J Q j L * ((M:ℝ)/Λ)^j)
    (s := range (M+1)) (a := 0) ?_ (mem_range.mpr (by omega))
  · simpa [moment_class_coefficient_zero J Q L hL] using hh
  · intro j hj
    exact mul_nonneg (hn j) (pow_nonneg (div_nonneg (by positivity) hΛ.le) _)

/-- The checked lower second moment and upper mixed moment yield a positive
absolute gap once the cancellation coefficient is at most one quarter. -/
theorem actual_moment_positive_gap (P : Finset ℕ) (J : Finset ℤ)
    (M Q : ℕ) (L Λ Y : ℝ) (w χ : ℝ → ℝ) (target : ℤ → ℕ → ℕ)
    (hL : 0 < L) (hΛ : 0 < Λ) (c ε : ℝ) (hc : c ≤ 1/4) (hε : ε ≤ 1/16)
    (hsecond : (∑ j ∈ range (M+1), momentClassCoefficient J Q j L * ((M:ℝ)/Λ)^j) / 2 - ε ≤
      (∑ n ∈ P, Real.log n * (fullSimplexDivisorWeight n M w χ L J)^2) / Y)
    (hmixed : (∑ n ∈ P, Real.log n *
      (((J.filter (fun a => (target a n).Prime)).card:ℕ):ℝ) *
      (fullSimplexDivisorWeight n M w χ L J)^2) / Y ≤
      c * (∑ j ∈ range (M+1), momentClassCoefficient J Q j L * ((M:ℝ)/Λ)^j) + ε) :
    (1/8:ℝ) ≤
      (∑ n ∈ P, Real.log n * (fullSimplexDivisorWeight n M w χ L J)^2) / Y -
      (∑ n ∈ P, Real.log n *
        (((J.filter (fun a => (target a n).Prime)).card:ℕ):ℝ) *
        (fullSimplexDivisorWeight n M w χ L J)^2) / Y := by
  have hmass := moment_class_mass_ge_one J Q M L Λ hL hΛ
  have hmass0 : 0 ≤ ∑ j ∈ range (M+1), momentClassCoefficient J Q j L * ((M:ℝ)/Λ)^j := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) hmass0]

#print axioms actual_moment_positive_gap
#print axioms moment_class_coefficient_zero
#print axioms moment_class_mass_ge_one
end PrimeShifts
