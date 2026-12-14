module
public import PaperBlockGenericDensityRoot
public import PrimeSourceSingleLevel

@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Under one positive short-interval source level, the density criterion has
an explicitly positive-shift witness. The source estimate is a hypothesis. -/
theorem density_one_iff_positive_shifts_of_single_integer_source_level
    (θ level : ℝ) (hlevel : 0 < level) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1)
    (D B : ℝ → ℝ) (hD : ∀ᶠ x : ℝ in atTop, 1 ≤ D x)
    (hcap : ∀ᶠ x : ℝ in atTop, D x ≤ x)
    (hsource : ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ᶠ L : ℝ in atTop,
        let T : ℝ := ⌊2 * Real.exp L⌋₊
        (∑ q ∈ Finset.Icc 1 ⌊T^level / (Real.log T)^C⌋₊,
          sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
          K * (T^θ / (Real.log T)^k)) :
    (∃ H : ℝ → Finset ℤ,
      (∀ᶠ x : ℝ in atTop, AdmissibleShifts (D x) (H x) ∧
        (∀ h ∈ H x, 0 < h) ∧ ((H x).card : ℝ) ≤ B x) ∧
      Tendsto (fun x : ℝ => inBlockMissFraction x (x ^ θ) (H x)) atTop (𝓝 0)) ↔
    Tendsto (fun x : ℝ => D x / Real.log x) atTop atTop ∧
      Tendsto (fun x : ℝ => B x * Real.log (Real.log (D x / Real.log x)) / Real.log x) atTop atTop := by
  have hsmall := integer_source_all_smaller_of_one θ level hlevel hsource
  have hθpos : 0 < θ := by linarith
  constructor
  · rintro ⟨H,hH,hmiss⟩
    apply (density_one_iff_of_real_block_moments_and_integer_source_level θ level hlevel hθlow hθ D B hD hcap hsmall).mp
    exact ⟨H, (by filter_upwards [hH] with x hx; exact ⟨hx.1,hx.2.2⟩), hmiss⟩
  · rintro ⟨hdiv,hbudget⟩
    obtain ⟨ρ, σ, σ', σ₁, τ, hρ, hgap, hσσ, hσσ₁, hτ, hτθ, hmargin, hupper⟩ :=
      generic_source_level_exponents θ level (by linarith) hlevel
    obtain ⟨hFullO,_⟩ := integer_source_supplies_root_cutoffs θ level ρ σ'
      hθpos hθ hρ (lt_trans hgap hσσ) (lt_trans hσσ₁ hupper) hsmall
    have hFull : ∀ T : ℕ, Tendsto (fun L : ℝ =>
        ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
          maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
            Real.exp (θ*L)) * L^T) atTop (𝓝 0) := by
      intro T
      apply tendsto_normalized_of_arbitrary_power_savings _ _ ?_ ?_ ?_ T
      · exact Filter.Eventually.of_forall (fun L => Finset.sum_nonneg (fun q hq => max_mangoldt_block_error_nonneg _ _ _))
      · exact Filter.Eventually.of_forall (fun L => Real.exp_pos _)
      · simpa only [squarefreeCorrelationModuli] using hFullO
    have hs := short_interval_prime_supply_of_modulus_one_saving θ hθ (by linarith)
      (full_modulus_one_saving_of_cutoff σ' θ (hFull 0))
    obtain ⟨H,hH,hmiss⟩ := densityOneCover_of_budget θ hθpos hθ hs D B hcap hdiv hbudget
    refine ⟨H,?_,?_⟩
    · filter_upwards [hH] with x hx
      exact ⟨hx.1,hx.2.1,hx.2.2.1⟩
    · simpa only [inBlockMissFraction] using hmiss

#print axioms density_one_iff_positive_shifts_of_single_integer_source_level
end PrimeShifts
