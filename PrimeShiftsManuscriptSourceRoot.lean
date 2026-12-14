module
public import PrimeSourceCompositeObstructions
public import PrimeSourcePositiveWitness

@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Main density criterion and both uniform per-list obstructions for the
manuscript range, conditional on the displayed Timofeev-level estimate.
The estimate itself is not formalized by this theorem. -/
theorem manuscript_density_and_uniform_obstructions_of_timofeev_source
    (θ : ℝ) (hθlow : (7:ℝ)/12 < θ) (hθ : θ ≤ 1)
    (hsource : ∀ k : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ L : ℝ in atTop,
        let T : ℝ := ⌊2 * Real.exp L⌋₊
        (∑ q ∈ Finset.Icc 1 ⌊T^((θ-11/20)/2)⌋₊,
          sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
          K * (T^θ / (Real.log T)^k)) :
    (∀ (D B : ℝ → ℝ),
      (∀ᶠ x : ℝ in atTop, 1 ≤ D x) → (∀ᶠ x : ℝ in atTop, D x ≤ x) →
      ((∃ H : ℝ → Finset ℤ,
        (∀ᶠ x : ℝ in atTop, AdmissibleShifts (D x) (H x) ∧
          (∀ h ∈ H x, 0 < h) ∧ ((H x).card : ℝ) ≤ B x) ∧
        Tendsto (fun x : ℝ => inBlockMissFraction x (x ^ θ) (H x)) atTop (𝓝 0)) ↔
      Tendsto (fun x : ℝ => D x / Real.log x) atTop atTop ∧
        Tendsto (fun x : ℝ => B x * Real.log (Real.log (D x / Real.log x)) / Real.log x) atTop atTop)) ∧
    (∀ (D B : ℝ → ℝ),
      (∀ᶠ x : ℝ in atTop, 1 ≤ D x) → (∀ᶠ x : ℝ in atTop, D x ≤ x) →
      ((∃ H : ℝ → Finset ℤ,
        (∀ᶠ x : ℝ in atTop, AdmissibleShifts (D x) (H x) ∧ ((H x).card : ℝ) ≤ B x) ∧
        Tendsto (fun x : ℝ => inBlockMissFraction x (x ^ θ) (H x)) atTop (𝓝 0)) ↔
      Tendsto (fun x : ℝ => D x / Real.log x) atTop atTop ∧
        Tendsto (fun x : ℝ => B x * Real.log (Real.log (D x / Real.log x)) / Real.log x) atTop atTop)) ∧
    (∀ (C : ℝ), 0 ≤ C → ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℝ → ℝ),
      Tendsto (fun L : ℝ => d L/L) atTop atTop →
      (∀ᶠ L : ℝ in atTop, d L ≤ Real.exp L) →
      ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
        AdmissibleShifts (d L) H →
        (H.card:ℝ) * Real.log (Real.log (d L/L)) / L ≤ C →
        δ ≤ ((compositeTargetSources (primesInBlock (Real.exp L) (Real.exp (θ*L))) H).card:ℝ) /
          (primesInBlock (Real.exp L) (Real.exp (θ*L))).card) ∧
    (∀ (B : ℝ), 0 < B → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ L : ℝ in atTop, ∀ R : ℝ, 1 ≤ R → R/L ≤ B → ∀ H : Finset ℤ,
        AdmissibleShifts R H →
        δ ≤ ((compositeTargetSources (primesInBlock (Real.exp L) (Real.exp (θ*L))) H).card:ℝ) /
          (primesInBlock (Real.exp L) (Real.exp (θ*L))).card) := by
  let level : ℝ := (θ-11/20)/2
  have hlevel : 0 < level := by dsimp [level]; linarith
  have hθlow' : (4:ℝ)/7 < θ := by linarith
  have hsingle : ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ᶠ L : ℝ in atTop,
        let T : ℝ := ⌊2 * Real.exp L⌋₊
        (∑ q ∈ Finset.Icc 1 ⌊T^level / (Real.log T)^C⌋₊,
          sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
          K * (T^θ / (Real.log T)^k) := by
    intro k
    obtain ⟨K,hK,hbound⟩ := hsource k
    refine ⟨0,K,le_refl 0,hK,?_⟩
    filter_upwards [hbound] with L hL
    simpa only [Real.rpow_zero, div_one, level] using hL
  refine ⟨?_,?_,?_,?_⟩
  · intro D B hD hcap
    exact density_one_iff_positive_shifts_of_single_integer_source_level θ level hlevel hθlow' hθ D B hD hcap hsingle
  · intro D B hD hcap
    exact density_one_iff_of_real_block_moments_and_integer_source_level θ level hlevel hθlow' hθ D B hD hcap
      (integer_source_all_smaller_of_one θ level hlevel hsingle)
  · exact (composite_obstructions_of_single_integer_source_level θ level hlevel hθlow' hθ hsingle).1
  · exact (composite_obstructions_of_single_integer_source_level θ level hlevel hθlow' hθ hsingle).2

#print axioms manuscript_density_and_uniform_obstructions_of_timofeev_source
end PrimeShifts
