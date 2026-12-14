module
public import ConditionedPaperMomentDistribution
public import DistributionIntegerRootInputs
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The uniform selected-class second moment follows from the same
integer-scale source-window hypothesis as the density-one root. -/
theorem conditioned_paper_uniform_second_of_integer_source
    (θ : ℝ) (_hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ : ℝ → ℝ)
    (η r : ℝ) (hη : 0 < η) (hr : 0 < r)
    (hlevel : (η+η)+(η+η) < 2*θ-8/7)
    (hwindow : (η+η)+(η+η)+1/2 < θ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, η ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (H : ℝ → Finset ℤ) (D : ℝ → ℤ) (C0 : ℝ) (hC0 : 0 ≤ C0)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ (∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L))
    (hselected : ∀ᶠ L : ℝ in atTop, (selectedShiftClasses (H L) L C0).Nonempty)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < 2*θ-8/7 →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ b ∈ selectedShiftClasses (H L) L C0,
        |paperSelectedFullError M w χ θ H L b| < ε ∧
        |paperSelectedHalfError M w χ θ H L b| < ε := by
  let β : ℝ := (((η+η)+(η+η)) + (2*θ-8/7))/2
  let τ : ℝ := (((η+η)+(η+η))+1/2+θ)/2
  have hgap : (η+η)+(η+η) < β := by dsimp [β]; linarith
  have hβ : β < 2*θ-8/7 := by dsimp [β]; linarith
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hτθ : τ < θ := by dsimp [τ]; linarith
  have hmargin : (η+η)+(η+η)+1/2 < τ := by dsimp [τ]; linarith
  have hθpos : 0 < θ := by linarith
  have hh := integer_source_supplies_root_cutoffs θ (2*θ-8/7) η β hθpos hθ hη hgap hβ hsource
  have hFull : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff β L),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) ≤ C * (Real.exp (θ*L) / L^T) := by
    simpa only [squarefreeCorrelationModuli, paperCorrelationCutoff] using hh.1
  have hHalf : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (η*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) ≤
          C * ((Real.exp (θ*L)/2) / L^T) := by
    simpa only [squarefreeCorrelationModuli] using hh.2
  exact conditioned_paper_uniform_second_from_distribution_bigO M w χ η r hη hr hw hwcompact hχ hcut hvanish
    β θ τ hgap hτ hτθ hθ hmargin hFull hHalf H D C0 hC0 hstruct hselected

#print axioms conditioned_paper_uniform_second_of_integer_source
end PrimeShifts
