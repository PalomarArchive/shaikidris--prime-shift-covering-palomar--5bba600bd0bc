module
public import PaperBlockGenericDensityRoot
public import PrimeSourceSingleLevel

@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- A single positive short-interval source level gives both uniform
per-list obstruction bounds. The source estimate is an explicit hypothesis. -/
theorem uniform_obstructions_of_single_integer_source_level
    (θ level : ℝ) (hlevel : 0 < level) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1)
    (hsource : ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ᶠ L : ℝ in atTop,
        let T : ℝ := ⌊2 * Real.exp L⌋₊
        (∑ q ∈ Finset.Icc 1 ⌊T^level / (Real.log T)^C⌋₊,
          sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
          K * (T^θ / (Real.log T)^k)) :
    (∀ (C : ℝ), 0 ≤ C → ∀ (d : ℝ → ℝ),
      Tendsto (fun L : ℝ => d L/L) atTop atTop →
      (∀ᶠ L : ℝ in atTop, d L ≤ Real.exp L) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
        AdmissibleShifts (d L) H →
        (H.card:ℝ) * Real.log (Real.log (d L/L)) / L ≤ C →
        δ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \ coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
          (primesInBlock (Real.exp L) (Real.exp (θ*L))).card) ∧
    (∀ (B : ℝ), 0 < B → ∀ (d : ℝ → ℝ),
      (∀ᶠ L : ℝ in atTop, 1 ≤ d L) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, d L/L ≤ B → ∀ H : Finset ℤ,
        AdmissibleShifts (d L) H →
        δ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \ coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
          (primesInBlock (Real.exp L) (Real.exp (θ*L))).card) := by
  have hs := integer_source_all_smaller_of_one θ level hlevel hsource
  obtain ⟨ρ, σ, σ', σ₁, τ, hρ, hgap, hσσ, hσσ₁, hτ, hτθ, hmargin, hupper⟩ :=
    generic_source_level_exponents θ level (by linarith) hlevel
  have hθpos : 0 < θ := by linarith
  obtain ⟨hFullO,hHalfO⟩ := integer_source_supplies_root_cutoffs θ level ρ σ'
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
  have hHalf : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0) := by
    intro T
    apply tendsto_normalized_of_arbitrary_power_savings _ _ ?_ ?_ ?_ T
    · exact Filter.Eventually.of_forall (fun L => Finset.sum_nonneg (fun q hq => max_mangoldt_block_error_nonneg _ _ _))
    · exact Filter.Eventually.of_forall (fun L => by positivity)
    · simpa only [squarefreeCorrelationModuli] using hHalfO
  constructor
  · intro C hC d hd hcap
    exact all_radius_uniform_obstruction_of_source_and_savings_level ρ σ σ' σ₁ θ τ C level hlevel
      hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ hθlow hC d hd hcap hs hFull hHalf
  · intro B hB d hd
    exact bounded_radius_uniform_obstruction_of_source_and_savings_level ρ σ σ' σ₁ θ τ B level hlevel
      hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ hθlow hB d hd hs hFull

#print axioms uniform_obstructions_of_single_integer_source_level
end PrimeShifts
