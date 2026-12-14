module
public import PaperIntegerSecondLower
public import SmallRadiusUniformConditionedGap
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

noncomputable def paperBlockStart (half : Bool) (θ L : ℝ) : ℝ :=
  if half then Real.exp L + Real.exp (θ*L)/2 else Real.exp L

noncomputable def paperBlockLength (half : Bool) (θ L : ℝ) : ℝ :=
  if half then Real.exp (θ*L)/2 else Real.exp (θ*L)

/-- The paper-block prime-hit gap follows from the source-window input and
the stated mixed-moment and marker geometry hypotheses. -/
theorem paper_block_positive_gap_from_integer_source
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
    (hcoefficient : (∫ x : ℝ in Ioi 0, (deriv G x)^2) *
      (C0 * (((B / ((M:ℝ)*Real.sqrt Λ)) * ∫ u, |u| * g u)^2 + (1/2:ℝ)^(M/2))) ≤ 1/4)
    (H : ℝ → Finset ℤ) (D : ℝ → ℤ) (hC0 : 0 ≤ C0)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ (∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L))
    (hselected : ∀ᶠ L : ℝ in atTop, (selectedShiftClasses (H L) L C0).Nonempty)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < 2*θ-8/7 →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k))
    (N : ℝ → ℕ)
    (hdata : ∀ᶠ L : ℝ in atTop, ∀ c ∈ selectedShiftClasses (H L) L C0,
      let W := primorial (smallRadiusCutoff L)
      let J := (H L).filter (shiftGoodInClass W c)
      let P := primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L)
      let Y := paperBlockLength half θ L
      0 < L ∧ 1 ≤ N L ∧ 0 < Y ∧ Real.exp (η*L) ≤ N L ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0) ∧
      (∀ n ∈ P.filter (fun n => n % W = c), 1 ≤ n) ∧
      (∀ n ∈ P.filter (fun n => n % W = c), ∀ a ∈ J,
        (n:ℤ)+a = ((((n:ℤ)+a).toNat:ℕ):ℤ) ∧ N L < ((n:ℤ)+a).toNat) ∧
      (J.card:ℝ) * (((W:ℝ)/(Nat.totient W:ℝ))/L) ≤ C0)
    (hmixed : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ c ∈ selectedShiftClasses (H L) L C0,
      let W := primorial (smallRadiusCutoff L)
      let J := (H L).filter (shiftGoodInClass W c)
      let P := primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L)
      let Y := paperBlockLength half θ L
      |(∑ a ∈ J, (∑ n ∈ P.filter (fun n => n % W = c),
        Real.log n * ((fullPrimeMarker (((n:ℤ)+a).toNat) L G)^2 *
          (simplexDeletedWeight (N L) n M w χ L J a)^2)) / (Y/(Nat.totient W:ℝ))) -
      ∑ j ∈ range (M+1), (j+1:ℝ)*((J.card.choose (j+1):ℕ):ℝ)*
        (((W:ℝ)/(Nat.totient W:ℝ))/L)^(j+1)*markedSquareCoefficient M j w χ G| < ε) :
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
  let J : ℝ → ℕ → Finset ℤ := fun L c => (H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) c)
  let classes : ℝ → Finset ℕ := fun L => selectedShiftClasses (H L) L C0
  let P : ℝ → Finset ℕ := fun L => primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L)
  let Y : ℝ → ℝ := paperBlockLength half θ
  have lower := paper_selected_second_lower_from_integer_source θ hθlow hθ M w χ η r hη hr hlevel hwindow
    hw hwcompact hχ hcut hvanish g β Λ hM hβ hΛ hgs hgc hgv hmass hsquare hgmoment hχbound hone hwformula
    H D C0 hC0 hstruct hselected hsource (1/16) (by norm_num)
  have hsecond : ∀ᶠ L : ℝ in atTop, ∀ c ∈ classes L,
      conditionedClassMass M (J L c) L Λ / 2 - 1/16 ≤
      (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = c),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L c))^2) /
          (Y L/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) := by
    filter_upwards [lower] with L h c hc
    have hh := h c hc
    cases half with
    | false => simpa only [P,Y,J,paperBlockStart,paperBlockLength,Bool.false_eq_true,ite_false] using hh.1
    | true => simpa only [P,Y,J,paperBlockStart,paperBlockLength,ite_true] using hh.2
  exact conditioned_uniform_prime_hit_positive_gap M w χ G η C0 J classes N P Y
    (fun _ a n => ((n:ℤ)+a).toNat) g Λ B hM hΛ hB hC0 hbudget hg hgs hgc hgzero hχ hχbound hcut
    hmass hsquare hlip hwformula hG0 hcoefficient hselected hdata hmixed hsecond

#print axioms paper_block_positive_gap_from_integer_source
end PrimeShifts
