module
public import DistributionBoundAssembly
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Auxiliary exponent choices for the lower endpoint 4/7, using the
Li-level cutoff 2θ−8/7. -/
theorem li_range_distribution_exponents (θ : ℝ) (hθ : (4:ℝ)/7 < θ) :
    ∃ ρ σ σ' σ₁ τ : ℝ,
      0 < ρ ∧ (ρ+ρ)+(ρ+ρ) < σ ∧ σ < σ' ∧ σ' < σ₁ ∧
      0 < τ ∧ τ < θ ∧ σ₁+1/2 < τ ∧ σ₁ < 2*θ-8/7 := by
  let d : ℝ := θ - 4/7
  have hd : 0 < d := by dsimp [d]; linarith
  refine ⟨d/40,d/8,d/4,d/2,(θ+1/2+d/2)/2,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    dsimp [d] at * <;> linarith

/-- Conditional density-one criterion down to θ>4/7. The Li-level
short-interval distribution bounds remain explicit mathematical hypotheses. -/
theorem density_one_iff_of_li_range_distribution_bigO
    (θ : ℝ) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1)
    (D B : ℝ → ℝ) (hD : ∀ᶠ x : ℝ in atTop, 1 ≤ D x)
    (hcap : ∀ᶠ x : ℝ in atTop, D x ≤ x)
    (hDist : ∀ ρ σ' : ℝ, 0 < ρ → (ρ+ρ)+(ρ+ρ) < σ' → σ' < 2*θ-8/7 →
      (∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
        (∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
          maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) ≤
          C * (Real.exp (θ*L) / L^T)) ∧
      (∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
        (∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
          maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) ≤
          C * ((Real.exp (θ*L)/2) / L^T))) :
    (∃ H : ℝ → Finset ℤ,
      (∀ᶠ x : ℝ in atTop, AdmissibleShifts (D x) (H x) ∧ ((H x).card : ℝ) ≤ B x) ∧
      Tendsto (fun x : ℝ => inBlockMissFraction x (x ^ θ) (H x)) atTop (𝓝 0)) ↔
    Tendsto (fun x : ℝ => D x / Real.log x) atTop atTop ∧
      Tendsto (fun x : ℝ => B x * Real.log (Real.log (D x / Real.log x)) / Real.log x) atTop atTop := by
  obtain ⟨ρ, σ, σ', σ₁, τ, hρ, hgap, hσσ, hσσ₁, hτ, hτθ, hmargin, hupper⟩ :=
    li_range_distribution_exponents θ hθlow
  obtain ⟨hFull,hHalf⟩ := hDist ρ σ' hρ (lt_trans hgap hσσ) (lt_trans hσσ₁ hupper)
  exact density_one_iff_of_distribution_bigO ρ σ σ' σ₁ θ τ
    hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ D B hD hcap hFull hHalf

#print axioms li_range_distribution_exponents
#print axioms density_one_iff_of_li_range_distribution_bigO
end PrimeShifts
