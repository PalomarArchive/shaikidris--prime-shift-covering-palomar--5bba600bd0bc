module
public import PrimePowerExactBudget
public import PrimeSourceLevelGRH

@[expose] public section

/-! # The adaptive shift budget on prescribed blocks under Dirichlet GRH -/

namespace PrimeShifts
open Filter Finset
open scoped Topology

/-- A character estimate suffices throughout the full range of exponents. -/
theorem blockDensityAndObstructions_grh (h : DirichletGRH)
    {θ : ℝ} (hθlow : 7/12 < θ) (hθ : θ ≤ 1) :
    BlockDensityAndObstructions θ :=
  manuscript_density_and_uniform_obstructions_of_timofeev_source θ hθlow hθ
    (prescribed_source_level_grh h hθlow hθ)

/-- The power-block case of (3.1) with the paper's integer floor. The missed
fraction constant is chosen before the divergent radius and the signed list. -/
theorem power_adaptive_composite_floor_budget_grh (h : DirichletGRH)
    {θ : ℝ} (hθlow : 7/12 < θ) (hθ : θ ≤ 1) (C : ℝ) (hC : 0 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : ℝ → ℝ,
      Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop →
      (∀ᶠ X : ℝ in atTop, D X ≤ X) →
      ∀ᶠ X : ℝ in atTop, ∀ H : Finset ℤ,
        AdmissibleShifts (D X) H →
        H.card ≤ ⌊C * Real.log X / Real.log (Real.log (D X / Real.log X))⌋₊ →
        δ * ((primesInBlock X (X^θ)).card : ℝ) ≤
          (compositeTargetSources (primesInBlock X (X^θ)) H).card :=
  power_adaptive_composite_floor_budget (blockDensityAndObstructions_grh h hθlow hθ) C hC

/-- On power-length blocks, the whole signed list at bounded radius misses a
fixed positive fraction even when targets may be outside the block. -/
theorem power_external_miss_bounded_radius_grh (h : DirichletGRH)
    {θ : ℝ} (hθlow : 7/12 < θ) (hθ : θ ≤ 1) (M : ℝ) (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ X : ℝ in atTop, ∀ D : ℝ, 1 ≤ D → D / Real.log X ≤ M → ∀ H : Finset ℤ,
        AdmissibleShifts D H → δ ≤ externalMissFraction X (X^θ) H :=
  power_external_miss_bounded_radius (blockDensityAndObstructions_grh h hθlow hθ) M hM

/-- The sharp power-block budget criterion for signed lists chosen separately
on each block, with targets tested even when they leave the block. -/
theorem power_external_density_one_iff_grh (h : DirichletGRH)
    {θ : ℝ} (hθlow : 7/12 < θ) (hθ : θ ≤ 1) (D B : ℝ → ℝ)
    (hD : ∀ᶠ X : ℝ in atTop, 1 ≤ D X) (hcap : ∀ᶠ X : ℝ in atTop, D X ≤ X) :
    ((∃ H : ℝ → Finset ℤ,
      (∀ᶠ X : ℝ in atTop, AdmissibleShifts (D X) (H X) ∧ ((H X).card : ℝ) ≤ B X) ∧
      Tendsto (fun X : ℝ => externalMissFraction X (X^θ) (H X)) atTop (𝓝 0)) ↔
      Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop ∧
        Tendsto (fun X : ℝ => B X * Real.log (Real.log (D X / Real.log X)) / Real.log X) atTop atTop) :=
  power_external_density_one_iff (blockDensityAndObstructions_grh h hθlow hθ) D B hD hcap

/-- The same criterion with strictly positive shifts and targets inside
the prescribed block. -/
theorem power_positive_internal_density_one_iff_grh (h : DirichletGRH)
    {θ : ℝ} (hθlow : 7/12 < θ) (hθ : θ ≤ 1) (D B : ℝ → ℝ)
    (hD : ∀ᶠ X : ℝ in atTop, 1 ≤ D X) (hcap : ∀ᶠ X : ℝ in atTop, D X ≤ X) :
    ((∃ H : ℝ → Finset ℤ,
      (∀ᶠ X : ℝ in atTop, AdmissibleShifts (D X) (H X) ∧ (∀ j ∈ H X, 0 < j) ∧
        ((H X).card : ℝ) ≤ B X) ∧
      Tendsto (fun X : ℝ => inBlockMissFraction X (X^θ) (H X)) atTop (𝓝 0)) ↔
      Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop ∧
        Tendsto (fun X : ℝ => B X * Real.log (Real.log (D X / Real.log X)) / Real.log X) atTop atTop) :=
  power_positive_internal_density_one_iff (blockDensityAndObstructions_grh h hθlow hθ) D B hD hcap

end PrimeShifts
