module
public import ConditionedDiagonalMomentSum
public import MomentConditionedPointBound
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- The diagonal tuples used by the paper-scale estimate are definitionally
those in the actual class-conditioned moment expansion. -/
theorem diagonalMoment_correlation_eq (M j : ℕ) (w χ : ℝ → ℝ)
    (L : ℝ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (b : ℕ)
    (S : Finset ℤ) (hs : S.card = j) :
    let W := primorial (smallRadiusCutoff L)
    divisorCorrelation (P.filter (fun p => p % W = b))
      ((boundedCorrelationTuples (j+j) N).filter (fun d => ∀ i, (d i).Coprime W))
      (diagonalMomentTuple j S)
      (fun d => truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd j i)) *
        truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.natAdd j i))) /
      (Y / (Nat.totient W : ℝ)) =
    conditionedFixedCorrelation M j j w χ L N P Y b S S := by
  simp only [conditionedFixedCorrelation, diagonalMomentTuple, dite_eq_left hs]

/-- This identity connects the generic error sum to the concrete diagonal
block, including the coefficient of every subset. -/
theorem diagonalMoment_error_sum_eq (M j : ℕ) (w χ : ℝ → ℝ)
    (L : ℝ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (b : ℕ)
    (J : Finset ℤ) (scale : ℝ) (A : 𝓢((Fin (j+j) → ℝ), ℂ)) :
    let W := primorial (smallRadiusCutoff L)
    (∑ S ∈ J.powersetCard j,
      (divisorCorrelation (P.filter (fun p => p % W = b))
        ((boundedCorrelationTuples (j+j) N).filter (fun d => ∀ i, (d i).Coprime W))
        (diagonalMomentTuple j S)
        (fun d => truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd j i)) *
          truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.natAdd j i))) /
        (Y / (Nat.totient W : ℝ)) -
        scale*(∫ y, A y * repeatedCoordinateKernel (diagonalMomentTuple j S) y).re)) =
    (∑ S ∈ J.powersetCard j,
      (conditionedFixedCorrelation M j j w χ L N P Y b S S -
        scale*(∫ y, A y * repeatedCoordinateKernel (diagonalMomentTuple j S) y).re)) := by
  apply Finset.sum_congr rfl
  intro S hS
  rw [diagonalMoment_correlation_eq M j w χ L N P Y b S (Finset.mem_powersetCard.mp hS).2]

#print axioms diagonalMoment_error_sum_eq
end PrimeShifts
