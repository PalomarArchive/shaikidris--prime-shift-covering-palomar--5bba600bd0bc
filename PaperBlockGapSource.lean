module
public import PaperBlockMixedSource
public import PaperIntegerGapBudget
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The real-block prime-hit gap under the common integer source-window
estimate, with the marked mixed moment and geometry discharged. -/
theorem paper_block_positive_gap_of_integer_source
    (θ : ℝ) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ G : ℝ → ℝ) (half : Bool)
    (η r : ℝ) (hη : 0 < η) (hr : 0 < r)
    (hlevel : (η+η)+(η+η) < 2*θ-8/7)
    (hwindow : (η+η)+(η+η)+1/2 < θ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, η ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (g : ℝ → ℝ) (β Λ : ℝ) (hM : 0 < M) (hβ : 0 < β) (hΛ : 0 < Λ)
    (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgv : ∃ s : ℝ, 0 < s ∧ ∀ u, u < s → g u = 0)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hgmoment : (∫ u, u*(g u)^2) < β/2)
    (hχbound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hone : ∀ x, |x| ≤ β → χ x = 1)
    (hwformula : w = fun u => (M:ℝ)/Real.sqrt Λ*g ((M:ℝ)*u))
    (C0 B : ℝ) (hB : 0 ≤ B) (hbudget : 4*C0 ≤ Λ)
    (hg : ∀ u, 0 ≤ g u) (hgzero : ∀ u, u < 0 → g u = 0)
    (hlip : ∀ s t, |χ s - χ t| ≤ B*|s-t|) (hG0 : G 0 = 1)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (hGs : ∀ x, η ≤ x → G x = 0)
    (hcoefficient : (∫ x : ℝ in Ioi 0, (deriv G x)^2) *
      (C0 * (((B / ((M:ℝ)*Real.sqrt Λ)) * ∫ u, |u| * g u)^2 + (1/2:ℝ)^(M/2))) ≤ 1/4)
    (H : ℝ → Finset ℤ) (D : ℝ → ℤ) (hC0 : 0 < C0)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ (∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L))
    (hweights : ∀ᶠ L : ℝ in atTop,
      (∑ h ∈ H L, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C0*L/4)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < 2*θ-8/7 →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k))
 :
    ∀ᶠ L : ℝ in atTop, ∀ c ∈ selectedShiftClasses (H L) L C0,
      let W := primorial (smallRadiusCutoff L)
      let J := (H L).filter (shiftGoodInClass W c)
      let P := primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L)
      let Y := paperBlockLength half θ L
      (1/8:ℝ) ≤
      (∑ n ∈ P.filter (fun n => n % W = c), Real.log n * (fullSimplexDivisorWeight n M w χ L J)^2) /
        (Y/(Nat.totient W:ℝ)) -
      (∑ n ∈ P.filter (fun n => n % W = c), Real.log n *
        (((J.filter (fun a => ((n:ℤ)+a).toNat.Prime)).card:ℕ):ℝ) *
          (fullSimplexDivisorWeight n M w χ L J)^2) / (Y/(Nat.totient W:ℝ)) := by
  let d : ℝ := min ((2*θ-8/7)-((η+η)+(η+η))) (θ-1/2-((η+η)+(η+η)))
  have hd : 0 < d := by dsimp [d]; apply lt_min <;> linarith
  have hdlevel : d ≤ (2*θ-8/7)-((η+η)+(η+η)) := min_le_left _ _
  have hdwindow : d ≤ θ-1/2-((η+η)+(η+η)) := min_le_right _ _
  let σ : ℝ := (η+η)+(η+η)+d/4
  let α : ℝ := (η+η)+(η+η)+d/2
  let κ : ℝ := (η+η)+(η+η)+3*d/4
  let τ : ℝ := (κ+1/2+θ)/2
  have hgap : (η+η)+(η+η) < σ := by dsimp [σ]; linarith
  have hσα : σ < α := by dsimp [σ,α]; linarith
  have hα : 0 < α := by dsimp [α]; linarith
  have hακ : α < κ := by dsimp [α,κ]; linarith
  have hκθ : κ+1/2 < θ := by dsimp [κ]; linarith
  have hτ : 0 < τ := by dsimp [τ,κ]; linarith
  have hτθ : τ < θ := by dsimp [τ]; linarith
  have hmargin : κ+1/2 < τ := by dsimp [τ]; linarith
  have hαlevel : α < 2*θ-8/7 := by dsimp [α]; linarith
  have hmixed := paper_block_uniform_marked_moment_of_integer_source M w χ G η r σ α κ θ τ C0
    hη hr hgap hσα hα hακ hτ hτθ hθ hmargin hC0 hw hwcompact hχ hcut hvanish hG hGc hGs
    half H D hstruct hweights hαlevel hsource
  exact paper_block_positive_gap_from_weight_budget θ hθlow hθ M w χ G half η r hη hr hlevel hwindow
    hw hwcompact hχ hcut hvanish g β Λ hM hβ hΛ hgs hgc hgv hmass hsquare hgmoment hχbound hone hwformula
    C0 B hB hbudget hg hgzero hlip hG0 hGs hcoefficient H D hC0 hstruct hweights hsource hmixed

#print axioms paper_block_positive_gap_of_integer_source
end PrimeShifts
