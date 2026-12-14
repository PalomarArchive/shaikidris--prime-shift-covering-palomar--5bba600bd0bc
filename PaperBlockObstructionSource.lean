module
public import PaperBlockSelectedObstruction
public import PaperBlockPrimeSource
public import PaperBlockGapSource
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- A positive fraction of the exact real paper block is missed under the
common source-window estimate and the displayed witness/weight conditions. -/
theorem paper_block_missed_fraction_of_integer_source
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
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop,
      let X := paperBlockStart half θ L
      let Y := paperBlockLength half θ L
      let P := primesInBlock X Y
      δ ≤ ((P \ coveredPrimes X Y (H L)).card:ℝ)/P.card := by
  classical
  have hgapL := paper_block_positive_gap_of_integer_source θ hθlow hθ M w χ G half η r hη hr hlevel hwindow
    hw hwcompact hχ hcut hvanish g β Λ hM hβ hΛ hgs hgc hgv hmass hsquare hgmoment hχbound hone hwformula
    C0 B hB hbudget hg hgzero hlip hG0 hG hGc hGs hcoefficient H D hC0 hstruct hweights hsource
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
  obtain ⟨A,hA,hfourth⟩ := paper_block_uniform_fourth_of_integer_source M w χ η σ α κ θ τ C0
    hη hgap hσα hα hακ hτ hτθ hθ hmargin hC0 hw hwcompact hχ hcut half H D hstruct hweights hαlevel hsource
  have hB : 0 < A+1 := by linarith
  have hBV := paper_block_prime_bigO_of_integer_source α κ θ τ hα hακ hτ hτθ hθ hmargin half hαlevel hsource
  have hY : ∀ᶠ L : ℝ in atTop, 0 ≤ paperBlockLength half θ L :=
    Filter.Eventually.of_forall (fun L => by cases half <;> simp [paperBlockLength] <;> positivity)
  have hsave := normalize_arbitrary_power_savings
    (fun L => ∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff α L),
      maxReducedProgressionError (primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L))
        (paperBlockLength half θ L) q)
    (paperBlockLength half θ) hY hBV 0
  have hobstruction := paper_block_selected_moment_obstruction θ hθ half
  refine ⟨(1/8:ℝ)^2/(A+1)/8, by positivity, ?_⟩
  filter_upwards [hgapL,hfourth,hstruct,hweights,hsave,hobstruction,eventually_ge_atTop (1:ℝ)] with L hg hf hs hw' hv ho hL
  let W := primorial (smallRadiusCutoff L)
  let X := paperBlockStart half θ L
  let Y := paperBlockLength half θ L
  let P := primesInBlock X Y
  have hYpos : 0 < Y := by dsimp [Y]; cases half <;> simp [paperBlockLength] <;> positivity
  have hφ : 0 < (Nat.totient W:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (primorial_pos _)
  have hcut : 1 ≤ paperCorrelationCutoff α L := by
    have hh : (0:ℝ) < (paperCorrelationCutoff α L:ℝ) := (Real.exp_pos _).trans_le (Nat.le_ceil _)
    exact_mod_cast (show 0 < paperCorrelationCutoff α L by exact_mod_cast hh)
  have hsub : squarefreeCorrelationModuli 1 ⊆ squarefreeCorrelationModuli (paperCorrelationCutoff α L) := by
    intro q hq
    obtain ⟨hi,hqsf⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1,hqle⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1,hqle.trans hcut⟩,hqsf⟩
  have hsave1 : (∑ q ∈ squarefreeCorrelationModuli 1, maxReducedProgressionError P Y q) ≤ Y := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq hn => maxReducedProgressionError_nonneg P Y q)
    exact hh.trans (by simpa [P,X,Y] using hv)
  apply ho (H L) (D L) C0 M w χ (1/8) (A+1) hs.2.2.1 (fun a ha => (hs.2.2.2 a ha).2)
    hC0 (by norm_num) hB hw' hsave1
  · intro c hc
    have h := hg c hc
    let J := (H L).filter (shiftGoodInClass W c)
    let S : ℝ := ∑ n ∈ P.filter (fun n => n%W=c), Real.log n * (fullSimplexDivisorWeight n M w χ L J)^2
    let T : ℝ := ∑ n ∈ P.filter (fun n => n%W=c), Real.log n *
      (((J.filter (fun a => ((n:ℤ)+a).toNat.Prime)).card:ℕ):ℝ) * (fullSimplexDivisorWeight n M w χ L J)^2
    change (1/8:ℝ) ≤ S/(Y/(Nat.totient W:ℝ)) - T/(Y/(Nat.totient W:ℝ)) at h
    have heq : (S/(Y/(Nat.totient W:ℝ)) - T/(Y/(Nat.totient W:ℝ))) / (Nat.totient W:ℝ) = S/Y - T/Y := by
      field_simp
      <;> ring
    have hh := div_le_div_of_nonneg_right h hφ.le
    rw [heq] at hh
    simpa only [S,T,div_mul_eq_mul_div, ← Finset.sum_div] using hh
  · intro c hc
    have h := (abs_le.mp (hf c hc)).2
    let J := (H L).filter (shiftGoodInClass W c)
    let S : ℝ := ∑ n ∈ P.filter (fun n => n%W=c), Real.log n * (fullSimplexDivisorWeight n M w χ L J)^4
    change S/(Y/(Nat.totient W:ℝ)) ≤ A at h
    have heq : (S/(Y/(Nat.totient W:ℝ))) / (Nat.totient W:ℝ) = S/Y := by field_simp
    have hh := div_le_div_of_nonneg_right (show S/(Y/(Nat.totient W:ℝ)) ≤ A+1 by linarith) hφ.le
    rw [heq] at hh
    simpa only [S,div_mul_eq_mul_div, ← Finset.sum_div] using hh

#print axioms paper_block_missed_fraction_of_integer_source
end PrimeShifts
