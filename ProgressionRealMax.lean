module
public import ProgressionRealEnvelope
public import ProgressionMaxError
@[expose] public section
namespace PrimeShifts
open Finset

/-- The actual reduced-class maximum obeys the real-interval pointwise
bound on every modulus within the length and cutoff. -/
theorem real_max_progression_error_pointwise :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Y : ℝ) (K q : ℕ) (P : Finset ℕ) (z : ℝ),
      0 ≤ X → 1 ≤ Y → 2 ≤ K → 1 ≤ Real.log K → 1 ≤ z → Real.log K ≤ z →
      Real.log (((⌊X⌋₊ + ⌈Y⌉₊ + 1:ℕ):ℝ)) ≤ z → 0 < q → q ≤ K → (q:ℝ) ≤ Y →
      (∀ p ∈ P, p.Prime ∧ X ≤ p ∧ (p:ℝ) ≤ X+Y) →
      maxReducedProgressionError P Y q ≤ C*Y*z^2/(q:ℝ) := by
  obtain ⟨C,hC,hbound⟩ := prime_residue_error_pointwise_real
  refine ⟨C,hC,?_⟩
  intro X Y K q P z hX hY hK hlog hz hlogz htop hq hqK hqY hP
  classical
  unfold maxReducedProgressionError
  apply Finset.sup'_le
  intro a ha
  split_ifs with h
  · exact hbound X Y K q a P z hX hY hK hlog hz hlogz htop hq hqK hqY hP
  · positivity

/-- A real-interval unweighted maximum-error saving yields the weighted
saving needed by divisor correlation. -/
theorem real_max_progression_error_weighted_saving (m : ℕ) :
    ∃ C Cd : ℝ, 0 ≤ C ∧ 0 ≤ Cd ∧ ∀ (X Y : ℝ) (K : ℕ) (P : Finset ℕ) (z : ℝ) (k : ℕ),
      0 ≤ X → 1 ≤ Y → 2 ≤ K → 1 ≤ Real.log K → 1 ≤ z → C ≤ z →
      Real.log K ≤ z → Real.log (((⌊X⌋₊ + ⌈Y⌉₊ + 1:ℕ):ℝ)) ≤ z → (K:ℝ) ≤ Y →
      (∀ p ∈ P, p.Prime ∧ X ≤ p ∧ (p:ℝ) ≤ X+Y) →
      (∑ q ∈ squarefreeCorrelationModuli K, maxReducedProgressionError P Y q) ≤
        Y / z^(2*k+3+⌈((2:ℝ)^m)^2⌉₊) →
      (∑ q ∈ squarefreeCorrelationModuli K,
        (((2^m)^q.primeFactors.card : ℕ):ℝ) * maxReducedProgressionError P Y q) / Y ≤
        Real.sqrt Cd / z^k := by
  obtain ⟨C,hC,hpoint⟩ := real_max_progression_error_pointwise
  obtain ⟨Cd,hCd,hsaving⟩ := correlation_progression_error_saving m
  refine ⟨C,Cd,hC,hCd,?_⟩
  intro X Y K P z k hX hY hK hlog hz hCz hlogz htop hKY hP hsum
  have hYpos : 0 < Y := by linarith
  have hA : 0 ≤ C*Y*z^2 := by positivity
  have hAbound : C*Y*z^2 ≤ Y*z^3 := by
    have hh := mul_le_mul_of_nonneg_right hCz (show 0 ≤ Y*z^2 by positivity)
    nlinarith
  apply hsaving K (maxReducedProgressionError P Y) Y (C*Y*z^2) z k 3
    hK hlog hYpos hz hlogz hA hAbound
  · intro q hq
    exact maxReducedProgressionError_nonneg P Y q
  · intro q hq
    have hi := (Finset.mem_filter.mp hq).1
    have hq' := Finset.mem_Icc.mp hi
    have hqY : (q:ℝ) ≤ Y := by
      have hh : (q:ℝ) ≤ K := by exact_mod_cast hq'.2
      exact hh.trans hKY
    exact hpoint X Y K q P z hX hY hK hlog hz hlogz htop hq'.1 hq'.2 hqY hP
  · exact hsum

#print axioms real_max_progression_error_pointwise
#print axioms real_max_progression_error_weighted_saving
end PrimeShifts
