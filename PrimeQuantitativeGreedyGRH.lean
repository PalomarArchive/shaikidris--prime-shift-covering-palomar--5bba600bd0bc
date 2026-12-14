module
public import PrimeSelectedWindowsGRH

@[expose] public section

/-! # The prescribed-block maximum-gain algorithm under Dirichlet GRH -/

namespace PrimeShifts

open Filter Finset Real
open scoped Topology

/-- Uniformly over all maximum-gain tie choices in the full positive
radius, the fixed budget leaves at most the stated exponential fraction. -/
theorem three_quarter_greedy_fixed_budget_grh (hg : DirichletGRH) {β : ℝ}
    (hβ : 37/100 < β) (hβ' : β < 3/4) (C : ℝ) (hC : 0 < C) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      let P := partnerBlock X
      let k := ⌊C*log X/log (log X)⌋₊
      ∀ S : ℕ → Finset ℕ, S 0 = ∅ →
        (∀ i < k, ∃ h ∈ Icc 1 ⌊X^β⌋₊, S (i+1) = insert h (S i) ∧
          ∀ j ∈ Icc 1 ⌊X^β⌋₊, ((quantitativeMisses P P (S i)).filter (fun p => p+j ∈ P)).card ≤
            ((quantitativeMisses P P (S i)).filter (fun p => p+h ∈ P)).card) →
        inBlockMissFraction X (X^(3/4:ℝ)) ((S k).image (fun j : ℕ => (j:ℤ))) ≤
          exp (-(exp eulerMascheroniConstant*C)) + ε :=
  three_quarter_greedy_fixed_budget_of_selected_energy hβ hβ' zero_lt_one (by norm_num)
    (all_moduli_energy_grh hg hβ hβ' zero_lt_one).selected C hC

/-- A full positive-radius maximum-gain run exists on each sufficiently
large prescribed block and satisfies the fixed-budget estimate. -/
theorem exists_three_quarter_greedy_fixed_budget_grh (hg : DirichletGRH) {β : ℝ}
    (hβ : 37/100 < β) (hβ' : β < 3/4) (C : ℝ) (hC : 0 < C) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      let P := partnerBlock X
      let D := Icc 1 ⌊X^β⌋₊
      let k := ⌊C*log X/log (log X)⌋₊
      ∃ S : ℕ → Finset ℕ, S 0 = ∅ ∧
        (∀ i : ℕ, ∃ h ∈ D, S (i+1) = insert h (S i) ∧
          ∀ j ∈ D, ((quantitativeMisses P P (S i)).filter (fun p => p+j ∈ P)).card ≤
            ((quantitativeMisses P P (S i)).filter (fun p => p+h ∈ P)).card) ∧
        S k ⊆ D ∧ (S k).card ≤ k ∧
        inBlockMissFraction X (X^(3/4:ℝ)) ((S k).image (fun j : ℕ => (j:ℤ))) ≤
          exp (-(exp eulerMascheroniConstant*C)) + ε :=
  exists_three_quarter_greedy_fixed_budget_of_selected_energy hβ hβ' zero_lt_one (by norm_num)
    (all_moduli_energy_grh hg hβ hβ' zero_lt_one).selected C hC

end PrimeShifts
