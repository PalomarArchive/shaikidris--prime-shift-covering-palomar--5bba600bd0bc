module
public import PrimeSourceAllRadiusUniformConstant
public import PrimeSourceBoundedUniformConstant
public import PrimeTargetBudgetComposite

@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- The paper's two composite-target obstruction bounds, conditional on one
positive short-interval source level. Constants are independent of the radius. -/
theorem composite_obstructions_of_single_integer_source_level
    (θ level : ℝ) (hlevel : 0 < level) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1)
    (hsource : ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ᶠ L : ℝ in atTop,
        let T : ℝ := ⌊2 * Real.exp L⌋₊
        (∑ q ∈ Finset.Icc 1 ⌊T^level / (Real.log T)^C⌋₊,
          sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
          K * (T^θ / (Real.log T)^k)) :
    (∀ C : ℝ, 0 ≤ C → ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ → ℝ,
      Tendsto (fun L : ℝ => d L/L) atTop atTop →
      (∀ᶠ L : ℝ in atTop, d L ≤ Real.exp L) →
      ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
        AdmissibleShifts (d L) H →
        (H.card:ℝ) * Real.log (Real.log (d L/L)) / L ≤ C →
        δ ≤ ((compositeTargetSources (primesInBlock (Real.exp L) (Real.exp (θ*L))) H).card:ℝ) /
          (primesInBlock (Real.exp L) (Real.exp (θ*L))).card) ∧
    (∀ B : ℝ, 0 < B → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ L : ℝ in atTop, ∀ D : ℝ, 1 ≤ D → D/L ≤ B → ∀ H : Finset ℤ,
        AdmissibleShifts D H →
        δ ≤ ((compositeTargetSources (primesInBlock (Real.exp L) (Real.exp (θ*L))) H).card:ℝ) /
          (primesInBlock (Real.exp L) (Real.exp (θ*L))).card) := by
  have hs := integer_source_all_smaller_of_one θ level hlevel hsource
  obtain ⟨ρ, σ, σ', σ₁, τ, hρ, hgap, hσσ, hσσ₁, hτ, hτθ, hmargin, hupper⟩ :=
    generic_source_level_exponents θ level (by linarith) hlevel
  have hθpos : 0 < θ := by linarith
  obtain ⟨hFullO,_⟩ := integer_source_supplies_root_cutoffs θ level ρ σ'
    hθpos hθ hρ (lt_trans hgap hσσ) (lt_trans hσσ₁ hupper) hs
  have hFull : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
          Real.exp (θ*L)) * L^T) atTop (𝓝 0) := by
    intro T
    apply tendsto_normalized_of_arbitrary_power_savings _ _ ?_ ?_ ?_ T
    · exact Filter.Eventually.of_forall (fun L => Finset.sum_nonneg (fun q hq => max_mangoldt_block_error_nonneg _ _ _))
    · exact Filter.Eventually.of_forall (fun L => Real.exp_pos _)
    · simpa only [squarefreeCorrelationModuli] using hFullO
  have hsupply := short_interval_prime_supply_of_modulus_one_saving θ hθ (by linarith)
    (full_modulus_one_saving_of_cutoff σ' θ (hFull 0))
  constructor
  · intro C hC
    obtain ⟨δ,hδ,hmiss⟩ := all_divergent_real_radii_uniform_constant_of_single_source θ level hlevel hθlow hθ hsource C hC
    refine ⟨δ/2,by linarith,?_⟩
    intro d hd hcap
    exact divergent_budget_composite_from_nonprime θ C δ hθpos hC hδ hsupply d hd hcap (hmiss d hd hcap)
  · intro B hB
    obtain ⟨δ,hδ,hmiss⟩ := bounded_radius_uniform_constant_of_single_integer_source_level θ level hlevel hθlow hθ hsource B hB
    exact ⟨δ/2,by linarith,bounded_budget_composite_from_nonprime θ B δ hθpos hB hδ hsupply hmiss⟩

#print axioms composite_obstructions_of_single_integer_source_level
end PrimeShifts
