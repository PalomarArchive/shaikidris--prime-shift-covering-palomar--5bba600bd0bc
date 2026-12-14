module
public import PaperBlockPrimeSource
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The common source-window estimate supplies all prime-progression savings
on either exact paper block. -/
theorem paper_block_prime_bigO_of_integer_source_level
    (α κ θ τ level : ℝ) (hα : 0 < α) (hακ : α < κ) (hτ : 0 < τ) (hτθ : τ < θ)
    (hθ : θ ≤ 1) (hmargin : κ+1/2 < τ) (half : Bool) (hαlevel : α < level)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < level →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ᶠ L : ℝ in atTop,
        let T : ℝ := ⌊2*Real.exp L⌋₊
        (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
          sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
          K*(T^θ/(Real.log T)^k)) :
    ∀ T : ℕ, ∃ A : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff α L),
        maxReducedProgressionError (primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L))
          (paperBlockLength half θ L) q) ≤ A * (paperBlockLength half θ L / L^T) := by
  have hθpos : 0 < θ := lt_trans hτ hτθ
  obtain ⟨hF,hH⟩ := integer_source_gives_common_cutoff_inputs θ level hθpos hθ hsource α hα hαlevel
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
  exact hBV


/-- The uniform real-block marked moment from the same source-window input
as the density-one root, with the exponent margins displayed. -/
theorem paper_block_uniform_marked_moment_of_integer_source_level
    (M : ℕ) (w χ G : ℝ → ℝ) (η r σ α κ θ τ C0 level : ℝ)
    (hη : 0 < η) (hr : 0 < r) (hgap : (η+η)+(η+η) < σ)
    (hσα : σ < α) (hα : 0 < α) (hακ : α < κ) (hτ : 0 < τ)
    (hτθ : τ < θ) (hθ : θ ≤ 1) (hmargin : κ+1/2 < τ) (hC0 : 0 < C0)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, η ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, η ≤ x → G x = 0)
    (half : Bool) (H : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L)
    (hweights : ∀ᶠ L : ℝ in atTop,
      (∑ h ∈ H L, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C0*L/4)
    (hαlevel : α < level)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < level →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ᶠ L : ℝ in atTop,
        let T : ℝ := ⌊2*Real.exp L⌋₊
        (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
          sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
          K*(T^θ/(Real.log T)^k)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ b ∈ selectedShiftClasses (H L) L C0,
      let W := primorial (smallRadiusCutoff L)
      let J := (H L).filter (shiftGoodInClass W b)
      let P := primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L)
      let Y := paperBlockLength half θ L
      let N := ⌈Real.exp (η*L)⌉₊
      |(∑ a ∈ J, (∑ n ∈ P.filter (fun n => n % W = b),
        Real.log n * ((fullPrimeMarker (((n:ℤ)+a).toNat) L G)^2 *
          (simplexDeletedWeight N n M w χ L J a)^2)) / (Y/(Nat.totient W:ℝ))) -
      ∑ j ∈ range (M+1), (j+1:ℝ)*((J.card.choose (j+1):ℕ):ℝ)*
        (((W:ℝ)/(Nat.totient W:ℝ))/L)^(j+1)*markedSquareCoefficient M j w χ G| < ε := by
  have hθpos : 0 < θ := lt_trans hτ hτθ
  obtain ⟨hF,hH⟩ := integer_source_gives_common_cutoff_inputs θ level hθpos hθ hsource α hα hαlevel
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
  exact paper_block_uniform_marked_moment_of_prime_savings M w χ G η r σ α κ θ τ C0 hη hr hgap
    hσα hα hακ hτ hτθ hθ hmargin hC0 hw hwcompact hχ hcut hvanish hG hGc hGs half H D hstruct hweights hBV


/-- Uniform real-block fourth moments under the common integer source input. -/
theorem paper_block_uniform_fourth_of_integer_source_level
    (M : ℕ) (w χ : ℝ → ℝ) (η σ α κ θ τ C0 level : ℝ)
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
    (hαlevel : α < level)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < level →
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
  obtain ⟨hF,hH⟩ := integer_source_gives_common_cutoff_inputs θ level hθpos hθ hsource α hα hαlevel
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


#print axioms paper_block_prime_bigO_of_integer_source_level
#print axioms paper_block_uniform_marked_moment_of_integer_source_level
#print axioms paper_block_uniform_fourth_of_integer_source_level
end PrimeShifts
