module
public import SmallRadiusUniformRealObstructionsEndpoint
public import SmallRadiusRoundingFraction
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

theorem manuscript_rounded_bounded_real_radius_uniform_obstruction_le_one
    (ρ σ σ' σ₁ θ τ B : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσσ₁ : σ' < σ₁) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ₁+1/2 < τ) (hθ : θ ≤ 1)
    (hB : 0 ≤ B) (d : ℝ → ℝ)
    (hd : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ d L ∧ d L ≤ L^2 ∧ d L ≤ B*L)
    (hMangoldt : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) /
          (roundedFullY θ L:ℝ)) * L^T) atTop (𝓝 0))
    (hprime : Tendsto (fun L : ℝ => ((roundedFullPrimes θ L).card:ℝ)) atTop atTop) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      AdmissibleShifts (d L) H →
      δ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \ coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
        (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  obtain ⟨δ,hδ,hbound⟩ := rounded_bounded_real_radius_uniform_obstruction_le_one ρ σ σ' σ₁ θ τ B hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ hB d hd hMangoldt
  refine ⟨δ/2, by linarith, ?_⟩
  have hcount := hprime.eventually_ge_atTop (16/δ)
  filter_upwards [hbound,hcount] with L hboundL hcountL H hH
  apply rounded_missed_fraction_transfer θ L δ H hδ ?_ (hboundL H hH)
  have hh := (div_le_iff₀ hδ).mp hcountL
  nlinarith

#print axioms manuscript_rounded_bounded_real_radius_uniform_obstruction_le_one
theorem manuscript_rounded_divergent_real_radius_uniform_obstruction_le_one
    (ρ σ σ' σ₁ θ τ C : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσσ₁ : σ' < σ₁) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ₁+1/2 < τ) (hθ : θ ≤ 1)
    (hC : 0 ≤ C) (d : ℝ → ℝ)
    (hd : Tendsto (fun L : ℝ => d L/L) atTop atTop)
    (hupper : ∀ᶠ L : ℝ in atTop, d L ≤ L^2)
    (hMangoldt : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) /
          (roundedFullY θ L:ℝ)) * L^T) atTop (𝓝 0))
    (hprime : Tendsto (fun L : ℝ => ((roundedFullPrimes θ L).card:ℝ)) atTop atTop) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      AdmissibleShifts (d L) H →
      (H.card:ℝ) * Real.log (Real.log (d L/L)) / L ≤ C →
      δ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \ coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
        (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  obtain ⟨δ,hδ,hbound⟩ := rounded_divergent_real_radius_uniform_obstruction_le_one ρ σ σ' σ₁ θ τ C hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ hC d hd hupper hMangoldt
  refine ⟨δ/2, by linarith, ?_⟩
  have hcount := hprime.eventually_ge_atTop (16/δ)
  filter_upwards [hbound,hcount] with L hboundL hcountL H hH hbudget
  apply rounded_missed_fraction_transfer θ L δ H hδ ?_ (hboundL H hH hbudget)
  have hh := (div_le_iff₀ hδ).mp hcountL
  nlinarith

#print axioms manuscript_rounded_divergent_real_radius_uniform_obstruction_le_one
end PrimeShifts
