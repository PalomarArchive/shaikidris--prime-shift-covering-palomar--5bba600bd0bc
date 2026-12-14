module
public import SmallRadiusManuscriptFromSaving
public import SmallRadiusFullRoundingLimit
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

theorem manuscript_rounded_bounded_real_radius_uniform_obstruction_le_one_from_saving_real_input
    (ρ σ σ' σ₁ θ τ B : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσσ₁ : σ' < σ₁) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ₁+1/2 < τ) (hθ : θ ≤ 1)
    (hB : 0 ≤ B) (d : ℝ → ℝ)
    (hd : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ d L ∧ d L ≤ L^2 ∧ d L ≤ B*L)
    (hMangoldt : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
          Real.exp (θ*L)) * L^T) atTop (𝓝 0))
    :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      AdmissibleShifts (d L) H →
      δ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \ coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
        (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  apply manuscript_rounded_bounded_real_radius_uniform_obstruction_le_one_from_saving ρ σ σ' σ₁ θ τ B hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ hB d hd
  intro T
  have hσpos : 0 < σ' := by linarith
  exact rounded_full_mangoldt_saving_of_real σ' σ₁ θ τ hσpos hσσ₁ hτ hτθ hθ (by linarith) T (hMangoldt T)

#print axioms manuscript_rounded_bounded_real_radius_uniform_obstruction_le_one_from_saving_real_input
theorem manuscript_rounded_divergent_real_radius_uniform_obstruction_le_one_from_saving_real_input
    (ρ σ σ' σ₁ θ τ C : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσσ₁ : σ' < σ₁) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ₁+1/2 < τ) (hθ : θ ≤ 1)
    (hC : 0 ≤ C) (d : ℝ → ℝ)
    (hd : Tendsto (fun L : ℝ => d L/L) atTop atTop)
    (hupper : ∀ᶠ L : ℝ in atTop, d L ≤ L^2)
    (hMangoldt : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
          Real.exp (θ*L)) * L^T) atTop (𝓝 0))
    :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      AdmissibleShifts (d L) H →
      (H.card:ℝ) * Real.log (Real.log (d L/L)) / L ≤ C →
      δ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \ coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
        (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  apply manuscript_rounded_divergent_real_radius_uniform_obstruction_le_one_from_saving ρ σ σ' σ₁ θ τ C hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ hC d hd hupper
  intro T
  have hσpos : 0 < σ' := by linarith
  exact rounded_full_mangoldt_saving_of_real σ' σ₁ θ τ hσpos hσσ₁ hτ hτθ hθ (by linarith) T (hMangoldt T)

#print axioms manuscript_rounded_divergent_real_radius_uniform_obstruction_le_one_from_saving_real_input
end PrimeShifts
