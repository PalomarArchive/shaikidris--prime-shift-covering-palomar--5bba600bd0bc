module
public import ConditionedPaperDistributionBridge
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The exact paper-block moments follow uniformly from the same all-powers
full/half distribution hypotheses used in the density-one criterion. -/
theorem conditioned_paper_uniform_second_from_distribution_bigO
    (M : ℕ) (w χ : ℝ → ℝ)
    (η r : ℝ) (hη : 0 < η) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, η ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (β θ τ : ℝ) (hgap : (η+η)+(η+η) < β)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (hmargin : (η+η)+(η+η)+1/2 < τ)
    (hFullO : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff β L),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) ≤
        C * (Real.exp (θ*L) / L^T))
    (hHalfO : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (η*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) ≤
        C * ((Real.exp (θ*L)/2) / L^T))
    (H : ℝ → Finset ℤ) (D : ℝ → ℤ) (C0 : ℝ) (hC0 : 0 ≤ C0)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ (∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L))
    (hselected : ∀ᶠ L : ℝ in atTop, (selectedShiftClasses (H L) L C0).Nonempty) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ b ∈ selectedShiftClasses (H L) L C0,
        |paperSelectedFullError M w χ θ H L b| < ε ∧
        |paperSelectedHalfError M w χ θ H L b| < ε := by
  let σ : ℝ := 5*η/2
  let ρ : ℝ := 11*η/4
  let α : ℝ := 3*η
  let κ : ℝ := 7*η/2
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσρ : σ < ρ := by dsimp [σ,ρ]; linarith
  have hρα : ρ < α := by dsimp [ρ,α]; linarith
  have hακ : α < κ := by dsimp [α,κ]; linarith
  have hκτ : κ+1/2 < τ := by dsimp [κ]; linarith
  have hησ : η+η ≤ σ := by dsimp [σ]; linarith
  have hαβ : α ≤ β := by dsimp [α]; linarith
  have hα4 : α ≤ (η+η)+(η+η) := by dsimp [α]; linarith
  have hs := paper_moment_savings_of_distribution_bigO M η α β θ hαβ hα4 hFullO hHalfO
  exact conditioned_paper_uniform_selected_second M w χ η r hη hr hw hwcompact hχ hcut hvanish
    σ ρ α κ θ τ hσ hσρ hρα hακ hτ hτθ hθ hκτ hησ hs.1 hs.2 H D C0 hC0 hstruct hselected

#print axioms conditioned_paper_uniform_second_from_distribution_bigO
end PrimeShifts
