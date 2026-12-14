module
public import PaperBlockFourthMoment
public import PaperBlockMixedSource
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Uniform real-block fourth moments under the common integer source input. -/
theorem paper_block_uniform_fourth_of_integer_source
    (M : ℕ) (w χ : ℝ → ℝ) (η σ α κ θ τ C0 : ℝ)
    (hη : 0 < η) (hgap : (η+η)+(η+η) < σ)
    (hσα : σ < α) (hα : 0 < α) (hακ : α < κ) (hτ : 0 < τ)
    (hτθ : τ < θ) (hθ : θ ≤ 1) (hmargin : κ+1/2 < τ) (hC0 : 0 < C0)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, η ≤ |x| → χ x = 0)
    (half : Bool) (H : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L)
    (hweights : ∀ᶠ L : ℝ in atTop,
      (∑ h ∈ H L, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C0*L/4)
    (hαlevel : α < 2*θ-8/7)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < 2*θ-8/7 →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ᶠ L : ℝ in atTop,
        let T : ℝ := ⌊2*Real.exp L⌋₊
        (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
          sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
          K*(T^θ/(Real.log T)^k)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop, ∀ b ∈ selectedShiftClasses (H L) L C0,
      let W := primorial (smallRadiusCutoff L)
      let J := (H L).filter (shiftGoodInClass W b)
      let P := primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L)
      let Y := paperBlockLength half θ L
      |(∑ n ∈ P.filter (fun n => n % W = b),
        Real.log n * (fullSimplexDivisorWeight n M w χ L J)^4) /
          (Y/(Nat.totient W:ℝ))| ≤ A := by
  have hθpos : 0 < θ := lt_trans hτ hτθ
  obtain ⟨hF,hH⟩ := integer_source_gives_common_cutoff_inputs θ (2*θ-8/7) hθpos hθ hsource α hα hαlevel
  have hO : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff α L),
        maxMangoldtBlockError (paperBlockStart half θ L) (paperBlockLength half θ L) q) ≤
        C * (paperBlockLength half θ L / L^T) := by
    cases half with
    | false => simpa only [squarefreeCorrelationModuli,paperCorrelationCutoff,paperBlockStart,paperBlockLength,Bool.false_eq_true,ite_false] using hF
    | true => simpa only [squarefreeCorrelationModuli,paperCorrelationCutoff,paperBlockStart,paperBlockLength,ite_true] using hH
  have hpos : ∀ᶠ L : ℝ in atTop, 0 < paperBlockLength half θ L :=
    Filter.Eventually.of_forall (fun L => by cases half <;> simp [paperBlockLength] <;> positivity)
  have hn : ∀ᶠ L : ℝ in atTop, 0 ≤
      ∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff α L),
        maxMangoldtBlockError (paperBlockStart half θ L) (paperBlockLength half θ L) q :=
    Filter.Eventually.of_forall (fun L => Finset.sum_nonneg (fun q hq => max_mangoldt_block_error_nonneg _ _ _))
  have hMangoldt : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff α L),
        maxMangoldtBlockError (paperBlockStart half θ L) (paperBlockLength half θ L) q) /
          paperBlockLength half θ L) * L^T) atTop (𝓝 0) := by
    intro T
    exact tendsto_normalized_of_arbitrary_power_savings _ _ hn hpos hO T
  have hBV := paper_block_prime_bigO_of_mangoldt α κ θ τ hα hακ hτ hτθ hθ hmargin half hMangoldt
  exact paper_block_uniform_fourth_of_prime_savings M w χ η σ α κ θ τ C0 hη hgap hσα hα hακ hτ hτθ
    hθ hmargin hC0 hw hwcompact hχ hcut half H D hstruct hweights hBV

#print axioms paper_block_uniform_fourth_of_integer_source
end PrimeShifts
