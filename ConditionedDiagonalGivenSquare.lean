module
public import ConditionedGivenMoment
public import MomentBochnerTonelli
public import MomentTranslationPositive
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped Topology SchwartzMap ContDiff

/-- For any matched paired test and its chosen Fourier weight, the diagonal
kernel coefficient is the square integral of the actual simplex integrand. -/
theorem conditioned_diagonal_given_weight_square (M j : ℕ) (w χ : ℝ → ℝ)
    (ρ r : ℝ) (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (F : EuclideanSpace ℝ (Fin (j+j)) → ℂ) (Z : 𝓢((Fin (j+j) → ℝ), ℂ))
    (hF : ContDiff ℝ ∞ F) (hrep : CorrelationDampedRep F Z)
    (hmatch : ∀ v : Fin (j+j) → ℝ, (∀ q, 0 ≤ v q) → F (WithLp.toLp 2 v) =
      ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => v (Fin.castAdd j q)) *
        orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => v (Fin.natAdd j q)) : ℝ) : ℂ))
    (h : Fin j → ℤ) (hh : Function.Injective h) :
    (∫ y, Z y * repeatedCoordinateKernel (Fin.append h h) y) =
      ((∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
        (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ) : ℂ) := by
  let F' : (Fin (j+j) → ℝ) → ℂ := fun v => F (WithLp.toLp 2 v)
  have hF' : ContDiff ℝ ∞ F' := hF.comp PiLp.contDiff_toLp
  have hrep' : fourierPhaseEval Z = physicalDamp F' := by
    funext v
    exact (damped_representation_to_unit F Z hrep v).symm
  rw [diagonal_kernel_eq_physical_of_smooth F Z hF hrep h hh]
  change physicalPairOperators F' (diagonalPairList j) (fun _ => 0) = _
  rw [physicalPairOperators_separate F' Z hF' hrep']
  rw [canonical_diagonal_translations_integrand M w χ ρ r hw hwcompact hχ hcut hvanish F' Z hF' hrep' hmatch]
  exact canonical_diagonal_translations_square M j w χ ρ r hw hwcompact hχ hcut hvanish

#print axioms conditioned_diagonal_given_weight_square
end PrimeShifts
