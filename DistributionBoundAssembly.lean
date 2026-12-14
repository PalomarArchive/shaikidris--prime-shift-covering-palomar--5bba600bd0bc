module
public import PrimeSupplyFromDistribution
public import DistributionNormalizationLimit
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- The density-one criterion from the usual all-powers short-interval error
bounds. Those bounds remain hypotheses; this does not prove the distribution
theorem. -/
theorem density_one_iff_of_distribution_bigO
    (ρ σ σ' σ₁ θ τ : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσσ₁ : σ' < σ₁) (hτ : 0 < τ) (hτθ : τ < θ)
    (hmargin : σ₁+1/2 < τ) (hθ : θ ≤ 1)
    (D B : ℝ → ℝ) (hD : ∀ᶠ x : ℝ in atTop, 1 ≤ D x)
    (hcap : ∀ᶠ x : ℝ in atTop, D x ≤ x)
    (hFullO : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) ≤
        C * (Real.exp (θ*L) / L^T))
    (hHalfO : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) ≤
        C * ((Real.exp (θ*L)/2) / L^T)) :
    (∃ H : ℝ → Finset ℤ,
      (∀ᶠ x : ℝ in atTop, AdmissibleShifts (D x) (H x) ∧ ((H x).card : ℝ) ≤ B x) ∧
      Tendsto (fun x : ℝ => inBlockMissFraction x (x ^ θ) (H x)) atTop (𝓝 0)) ↔
    Tendsto (fun x : ℝ => D x / Real.log x) atTop atTop ∧
      Tendsto (fun x : ℝ => B x * Real.log (Real.log (D x / Real.log x)) / Real.log x) atTop atTop := by
  apply density_one_iff_of_distribution_savings_no_supply ρ σ σ' σ₁ θ τ
    hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ D B hD hcap
  · intro T
    apply tendsto_normalized_of_arbitrary_power_savings _ _ ?_ ?_ hFullO T
    · exact Filter.Eventually.of_forall (fun L => Finset.sum_nonneg (fun q hq =>
        max_mangoldt_block_error_nonneg _ _ _))
    · exact Filter.Eventually.of_forall (fun L => Real.exp_pos _)
  · intro T
    apply tendsto_normalized_of_arbitrary_power_savings _ _ ?_ ?_ hHalfO T
    · exact Filter.Eventually.of_forall (fun L => Finset.sum_nonneg (fun q hq =>
        max_mangoldt_block_error_nonneg _ _ _))
    · exact Filter.Eventually.of_forall (fun L => by positivity)

#print axioms density_one_iff_of_distribution_bigO
end PrimeShifts
