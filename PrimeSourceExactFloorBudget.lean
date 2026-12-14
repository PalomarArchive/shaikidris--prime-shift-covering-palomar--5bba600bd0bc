module
public import PrimeSourceCompositeObstructions

@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- The literal floored list budget implies its dimensionless form. -/
theorem floor_shift_budget_implies_normalized
    (L C g : ℝ) (hL : 0 < L) (hC : 0 ≤ C) (hg : 0 < g) (k : ℕ)
    (hk : k ≤ ⌊C*L/g⌋₊) : (k:ℝ)*g/L ≤ C := by
  have hfloor : ((⌊C*L/g⌋₊:ℕ):ℝ) ≤ C*L/g :=
    Nat.floor_le (div_nonneg (mul_nonneg hC hL.le) hg.le)
  have hk' : (k:ℝ) ≤ C*L/g := (by exact_mod_cast hk : (k:ℝ) ≤ (⌊C*L/g⌋₊:ℝ)).trans hfloor
  have hm := mul_le_mul_of_nonneg_right hk' hg.le
  have heq : C*L/g*g = C*L := div_mul_cancel₀ _ (ne_of_gt hg)
  rw [heq] at hm
  exact (div_le_iff₀ hL).2 hm

/-- Equation (3.1)'s integer floor budget, for every divergent real radius,
with the short-interval source estimate still stated as a hypothesis. -/
theorem composite_obstruction_with_paper_floor_budget
    (θ level : ℝ) (hlevel : 0 < level) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1)
    (hsource : ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ᶠ L : ℝ in atTop,
        let T : ℝ := ⌊2 * Real.exp L⌋₊
        (∑ q ∈ Finset.Icc 1 ⌊T^level / (Real.log T)^C⌋₊,
          sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
          K * (T^θ / (Real.log T)^k))
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ → ℝ,
      Tendsto (fun L : ℝ => d L/L) atTop atTop →
      (∀ᶠ L : ℝ in atTop, d L ≤ Real.exp L) →
      ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
        AdmissibleShifts (d L) H →
        H.card ≤ ⌊C*L / Real.log (Real.log (d L/L))⌋₊ →
        δ ≤ ((compositeTargetSources (primesInBlock (Real.exp L) (Real.exp (θ*L))) H).card:ℝ) /
          (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  obtain ⟨δ,hδ,hbound⟩ := (composite_obstructions_of_single_integer_source_level θ level hlevel hθlow hθ hsource).1 C hC
  refine ⟨δ,hδ,?_⟩
  intro d hd hcap
  have hdouble := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hd
  filter_upwards [hbound d hd hcap,hdouble.eventually_gt_atTop 0,eventually_gt_atTop (0:ℝ)] with L hm hg hL H hH hk
  simp only [Function.comp_apply] at hg
  exact hm H hH (floor_shift_budget_implies_normalized L C _ hL hC hg H.card hk)

#print axioms floor_shift_budget_implies_normalized
#print axioms composite_obstruction_with_paper_floor_budget
end PrimeShifts
