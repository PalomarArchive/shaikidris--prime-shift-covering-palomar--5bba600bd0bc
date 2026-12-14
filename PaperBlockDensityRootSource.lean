module
public import PaperBlockDensityObstructions
public import DistributionLiRange
public import DistributionIntegerRootInputs
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Density-one criterion through the exact real-block moment chain, under
an explicit integer-scale source-window distribution estimate. -/
theorem density_one_iff_of_real_block_moments_and_integer_source
    (θ : ℝ) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1)
    (D B : ℝ → ℝ) (hD : ∀ᶠ x : ℝ in atTop, 1 ≤ D x)
    (hcap : ∀ᶠ x : ℝ in atTop, D x ≤ x)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < 2*θ-8/7 →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k)) :
    (∃ H : ℝ → Finset ℤ,
      (∀ᶠ x : ℝ in atTop, AdmissibleShifts (D x) (H x) ∧ ((H x).card : ℝ) ≤ B x) ∧
      Tendsto (fun x : ℝ => inBlockMissFraction x (x ^ θ) (H x)) atTop (𝓝 0)) ↔
    Tendsto (fun x : ℝ => D x / Real.log x) atTop atTop ∧
      Tendsto (fun x : ℝ => B x * Real.log (Real.log (D x / Real.log x)) / Real.log x) atTop atTop := by
  obtain ⟨ρ, σ, σ', σ₁, τ, hρ, hgap, hσσ, hσσ₁, hτ, hτθ, hmargin, hupper⟩ :=
    li_range_distribution_exponents θ hθlow
  have hθpos : 0 < θ := by linarith
  obtain ⟨hFullO,hHalfO⟩ := integer_source_supplies_root_cutoffs θ (2*θ-8/7) ρ σ'
    hθpos hθ hρ (lt_trans hgap hσσ) (lt_trans hσσ₁ hupper) hsource
  have hFull : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
          Real.exp (θ*L)) * L^T) atTop (𝓝 0) := by
    intro T
    apply tendsto_normalized_of_arbitrary_power_savings _ _ ?_ ?_ ?_ T
    · exact Filter.Eventually.of_forall (fun L => Finset.sum_nonneg (fun q hq => max_mangoldt_block_error_nonneg _ _ _))
    · exact Filter.Eventually.of_forall (fun L => Real.exp_pos _)
    · simpa only [squarefreeCorrelationModuli] using hFullO
  have hHalf : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0) := by
    intro T
    apply tendsto_normalized_of_arbitrary_power_savings _ _ ?_ ?_ ?_ T
    · exact Filter.Eventually.of_forall (fun L => Finset.sum_nonneg (fun q hq => max_mangoldt_block_error_nonneg _ _ _))
    · exact Filter.Eventually.of_forall (fun L => by positivity)
    · simpa only [squarefreeCorrelationModuli] using hHalfO
  have hθhalf : (1/2:ℝ) < θ := by linarith
  have hs := short_interval_prime_supply_of_modulus_one_saving θ hθ hθhalf
    (full_modulus_one_saving_of_cutoff σ' θ (hFull 0))
  have hob := density_one_obstructions_of_source_and_savings ρ σ σ' σ₁ θ τ
    hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ hθlow D hD hcap hsource hFull hHalf
  exact densityOneCover_iff_of_obstructions θ hθpos hθ hs D B hcap hob

#print axioms density_one_iff_of_real_block_moments_and_integer_source
end PrimeShifts
