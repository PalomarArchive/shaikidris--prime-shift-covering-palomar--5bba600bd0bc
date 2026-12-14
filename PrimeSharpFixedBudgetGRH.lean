module
public import PrimeSharpFixedBudget
public import PrimeSharpShiftProgressions
public import PrimeUniformResidueGRH

@[expose] public section

/-! # Character-distribution application for the fixed-budget lower bound -/

namespace PrimeShifts
open Filter Finset Real
open scoped Topology

/-- The complete primitive estimate yields the real-start progression
saving used in the fixed-power lower bound. -/
theorem threeQuarter_primeProgressionSaving_of_primitive
    (h : CompletePrimitiveMangoldtEstimate) : ThreeQuarterPrimeProgressionSaving :=
  threeQuarter_primeProgressionSaving_of_endpoint (real_endpoint_residue_error_of_primitive h)

/-- The exact fixed-power lower coefficient under Dirichlet GRH. -/
theorem threeQuarter_fixed_budget_composite_lower_grh
    (hg : DirichletGRH) {β C : ℝ}
    (hβ : 0 < β) (hβ₁ : β ≤ 1) (hC : 0 < C) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      let Y := X^(3/4:ℝ)
      let D : ℝ := ⌊X^β⌋₊
      let G := log (log (D/log X))
      ∀ H : Finset ℤ, AdmissibleShifts D H → H.card ≤ ⌊C*log X/G⌋₊ →
        1-8*exp eulerMascheroniConstant*C-ε ≤
          ((compositeTargetSources (primesInBlock X Y) H).card:ℝ)/(primesInBlock X Y).card :=
  threeQuarter_fixed_budget_composite_lower_of_progression
    (threeQuarter_primeProgressionSaving_of_primitive
      (completeWeighted_of_grh_ordinary hg (ordinaryChebyshevSqrtEstimate_grh hg))) hβ hβ₁ hC

end PrimeShifts
