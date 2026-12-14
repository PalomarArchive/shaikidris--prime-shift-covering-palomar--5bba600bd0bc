module
public import PaperBlockObstructionSource
public import PaperBlockGenericSourceLevel
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The uniform selected-class second moment follows from the same
integer-scale source-window hypothesis as the density-one root. -/
theorem conditioned_paper_uniform_second_of_integer_source_level
    (θ level : ℝ) (_hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ : ℝ → ℝ)
    (η r : ℝ) (hη : 0 < η) (hr : 0 < r)
    (hlevel : (η+η)+(η+η) < level)
    (hwindow : (η+η)+(η+η)+1/2 < θ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, η ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (H : ℝ → Finset ℤ) (D : ℝ → ℤ) (C0 : ℝ) (hC0 : 0 ≤ C0)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ (∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L))
    (hselected : ∀ᶠ L : ℝ in atTop, (selectedShiftClasses (H L) L C0).Nonempty)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < level →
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
  let β : ℝ := (((η+η)+(η+η)) + level)/2
  let τ : ℝ := (((η+η)+(η+η))+1/2+θ)/2
  have hgap : (η+η)+(η+η) < β := by dsimp [β]; linarith
  have hβ : β < level := by dsimp [β]; linarith
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hτθ : τ < θ := by dsimp [τ]; linarith
  have hmargin : (η+η)+(η+η)+1/2 < τ := by dsimp [τ]; linarith
  have hθpos : 0 < θ := by linarith
  have hh := integer_source_supplies_root_cutoffs θ level η β hθpos hθ hη hgap hβ hsource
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


/-- The actual paper-block second moments have the common lower bound needed
by the prime-hit gap, under the same integer source-window input. -/
theorem paper_selected_second_lower_from_integer_source_level
    (θ level : ℝ) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ : ℝ → ℝ)
    (η r : ℝ) (hη : 0 < η) (hr : 0 < r)
    (hlevel : (η+η)+(η+η) < level)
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
    (H : ℝ → Finset ℤ) (D : ℝ → ℤ) (C0 : ℝ) (hC0 : 0 ≤ C0)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ (∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L))
    (hselected : ∀ᶠ L : ℝ in atTop, (selectedShiftClasses (H L) L C0).Nonempty)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < level →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ b ∈ selectedShiftClasses (H L) L C0,
      let W := primorial (smallRadiusCutoff L)
      let J := (H L).filter (shiftGoodInClass W b)
      conditionedClassMass M J L Λ / 2 - ε ≤
        (∑ n ∈ (primesInBlock (Real.exp L) (Real.exp (θ*L))).filter (fun n => n % W = b),
          Real.log n * (fullSimplexDivisorWeight n M w χ L J)^2) /
            (Real.exp (θ*L) / (Nat.totient W:ℝ)) ∧
      conditionedClassMass M J L Λ / 2 - ε ≤
        (∑ n ∈ (primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2)).filter
          (fun n => n % W = b), Real.log n * (fullSimplexDivisorWeight n M w χ L J)^2) /
            ((Real.exp (θ*L)/2) / (Nat.totient W:ℝ)) := by
  intro ε hε
  have he := conditioned_paper_uniform_second_of_integer_source_level θ level hθlow hθ M w χ η r hη hr hlevel hwindow
    hw hwcompact hχ hcut hvanish H D C0 hC0 hstruct hselected hsource ε hε
  filter_upwards [he,hstruct] with L he hs b hb
  let J := (H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) b)
  have hl := conditioned_main_lower M g χ β η Λ L J hM hβ hΛ hs.1 hgs hgc hgv
    hmass hsquare hgmoment hχ hχbound hone hcut
  rw [← hwformula] at hl
  have hh := he b hb
  have hf := (abs_lt.mp hh.1).1
  have hr := (abs_lt.mp hh.2).1
  dsimp only [paperSelectedFullError, paperSelectedHalfError] at hf hr
  exact ⟨by linarith,by linarith⟩


/-- The paper-block prime-hit gap follows from the source-window input and
the stated mixed-moment and marker geometry hypotheses. -/
theorem paper_block_positive_gap_from_integer_source_level
    (θ level : ℝ) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ G : ℝ → ℝ) (half : Bool)
    (η r : ℝ) (hη : 0 < η) (hr : 0 < r)
    (hlevel : (η+η)+(η+η) < level)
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
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < level →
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
  have lower := paper_selected_second_lower_from_integer_source_level θ level hθlow hθ M w χ η r hη hr hlevel hwindow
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


/-- The real-block prime-hit gap with the cutoff and marker geometry derived;
the source-window and mixed-moment estimates remain explicit inputs. -/
theorem paper_block_positive_gap_from_integer_source_and_mixed_level
    (θ level : ℝ) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ G : ℝ → ℝ) (half : Bool)
    (η r : ℝ) (hη : 0 < η) (hr : 0 < r)
    (hlevel : (η+η)+(η+η) < level)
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
    (hGs : ∀ x, η ≤ x → G x = 0)
    (hcoefficient : (∫ x : ℝ in Ioi 0, (deriv G x)^2) *
      (C0 * (((B / ((M:ℝ)*Real.sqrt Λ)) * ∫ u, |u| * g u)^2 + (1/2:ℝ)^(M/2))) ≤ 1/4)
    (H : ℝ → Finset ℤ) (D : ℝ → ℤ) (hC0 : 0 ≤ C0)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ (∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L))
    (hselected : ∀ᶠ L : ℝ in atTop, (selectedShiftClasses (H L) L C0).Nonempty)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < level →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k))
    (hmixed : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ c ∈ selectedShiftClasses (H L) L C0,
      let W := primorial (smallRadiusCutoff L)
      let J := (H L).filter (shiftGoodInClass W c)
      let P := primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L)
      let Y := paperBlockLength half θ L
      |(∑ a ∈ J, (∑ n ∈ P.filter (fun n => n % W = c),
        Real.log n * ((fullPrimeMarker (((n:ℤ)+a).toNat) L G)^2 *
          (simplexDeletedWeight (⌈Real.exp (η*L)⌉₊) n M w χ L J a)^2)) / (Y/(Nat.totient W:ℝ))) -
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
  have hη1 : η < 1 := by linarith
  have hdata := paper_block_selected_marker_geometry η θ hη hη1 half G hGs H D C0 hstruct
  exact paper_block_positive_gap_from_integer_source_level θ level hθlow hθ M w χ G half η r hη hr hlevel hwindow
    hw hwcompact hχ hcut hvanish g β Λ hM hβ hΛ hgs hgc hgv hmass hsquare hgmoment hχbound hone hwformula
    C0 B hB hbudget hg hgzero hlip hG0 hcoefficient H D hC0 hstruct hselected hsource
    (fun L => ⌈Real.exp (η*L)⌉₊) hdata hmixed


/-- The selected-class nonemptiness used by the prime-hit gap is supplied by
the manuscript's truncated shift-weight budget. -/
theorem paper_block_positive_gap_from_weight_budget_level
    (θ level : ℝ) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ G : ℝ → ℝ) (half : Bool)
    (η r : ℝ) (hη : 0 < η) (hr : 0 < r)
    (hlevel : (η+η)+(η+η) < level)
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
    (hGs : ∀ x, η ≤ x → G x = 0)
    (hcoefficient : (∫ x : ℝ in Ioi 0, (deriv G x)^2) *
      (C0 * (((B / ((M:ℝ)*Real.sqrt Λ)) * ∫ u, |u| * g u)^2 + (1/2:ℝ)^(M/2))) ≤ 1/4)
    (H : ℝ → Finset ℤ) (D : ℝ → ℤ) (hC0 : 0 < C0)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ (∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L))
    (hweights : ∀ᶠ L : ℝ in atTop,
      (∑ h ∈ H L, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C0*L/4)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < level →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k))
    (hmixed : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ c ∈ selectedShiftClasses (H L) L C0,
      let W := primorial (smallRadiusCutoff L)
      let J := (H L).filter (shiftGoodInClass W c)
      let P := primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L)
      let Y := paperBlockLength half θ L
      |(∑ a ∈ J, (∑ n ∈ P.filter (fun n => n % W = c),
        Real.log n * ((fullPrimeMarker (((n:ℤ)+a).toNat) L G)^2 *
          (simplexDeletedWeight (⌈Real.exp (η*L)⌉₊) n M w χ L J a)^2)) / (Y/(Nat.totient W:ℝ))) -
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
  have hselected : ∀ᶠ L : ℝ in atTop, (selectedShiftClasses (H L) L C0).Nonempty := by
    filter_upwards [hstruct,hweights,smallRadiusCutoff_tendsto.eventually_ge_atTop 2] with L hs hw' hK
    have hhalf := selected_half_of_truncated_weight_sum (H L) L C0 hs.1 hC0 hK hw'
    have hpos : (0:ℝ) < (reducedShiftClasses (primorial (smallRadiusCutoff L))).card := by
      rw [reducedShiftClasses_card]
      exact_mod_cast Nat.totient_pos.mpr (primorial_pos _)
    apply Finset.card_pos.mp
    have hspos : (0:ℝ) < (selectedShiftClasses (H L) L C0).card := by linarith
    exact_mod_cast hspos
  exact paper_block_positive_gap_from_integer_source_and_mixed_level θ level hθlow hθ M w χ G half η r hη hr hlevel hwindow
    hw hwcompact hχ hcut hvanish g β Λ hM hβ hΛ hgs hgc hgv hmass hsquare hgmoment hχbound hone hwformula
    C0 B hB hbudget hg hgzero hlip hG0 hGs hcoefficient H D hC0.le hstruct hselected hsource hmixed


/-- The real-block prime-hit gap under the common integer source-window
estimate, with the marked mixed moment and geometry discharged. -/
theorem paper_block_positive_gap_of_integer_source_level
    (θ level : ℝ) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ G : ℝ → ℝ) (half : Bool)
    (η r : ℝ) (hη : 0 < η) (hr : 0 < r)
    (hlevel : (η+η)+(η+η) < level)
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
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < level →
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
  let d : ℝ := min (level-((η+η)+(η+η))) (θ-1/2-((η+η)+(η+η)))
  have hd : 0 < d := by dsimp [d]; apply lt_min <;> linarith
  have hdlevel : d ≤ level-((η+η)+(η+η)) := min_le_left _ _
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
  have hαlevel : α < level := by dsimp [α]; linarith
  have hmixed := paper_block_uniform_marked_moment_of_integer_source_level M w χ G η r σ α κ θ τ C0 level
    hη hr hgap hσα hα hακ hτ hτθ hθ hmargin hC0 hw hwcompact hχ hcut hvanish hG hGc hGs
    half H D hstruct hweights hαlevel hsource
  exact paper_block_positive_gap_from_weight_budget_level θ level hθlow hθ M w χ G half η r hη hr hlevel hwindow
    hw hwcompact hχ hcut hvanish g β Λ hM hβ hΛ hgs hgc hgv hmass hsquare hgmoment hχbound hone hwformula
    C0 B hB hbudget hg hgzero hlip hG0 hGs hcoefficient H D hC0 hstruct hweights hsource hmixed


/-- A positive fraction of the exact real paper block is missed under the
common source-window estimate and the displayed witness/weight conditions. -/
theorem paper_block_missed_fraction_of_integer_source_level
    (θ level : ℝ) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ G : ℝ → ℝ) (half : Bool)
    (η r : ℝ) (hη : 0 < η) (hr : 0 < r)
    (hlevel : (η+η)+(η+η) < level)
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
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < level →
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
  have hgapL := paper_block_positive_gap_of_integer_source_level θ level hθlow hθ M w χ G half η r hη hr hlevel hwindow
    hw hwcompact hχ hcut hvanish g β Λ hM hβ hΛ hgs hgc hgv hmass hsquare hgmoment hχbound hone hwformula
    C0 B hB hbudget hg hgzero hlip hG0 hG hGc hGs hcoefficient H D hC0 hstruct hweights hsource
  let d : ℝ := min (level-((η+η)+(η+η))) (θ-1/2-((η+η)+(η+η)))
  have hd : 0 < d := by dsimp [d]; apply lt_min <;> linarith
  have hdlevel : d ≤ level-((η+η)+(η+η)) := min_le_left _ _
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
  have hαlevel : α < level := by dsimp [α]; linarith
  obtain ⟨A,hA,hfourth⟩ := paper_block_uniform_fourth_of_integer_source_level M w χ η σ α κ θ τ C0 level
    hη hgap hσα hα hακ hτ hτθ hθ hmargin hC0 hw hwcompact hχ hcut half H D hstruct hweights hαlevel hsource
  have hB : 0 < A+1 := by linarith
  have hBV := paper_block_prime_bigO_of_integer_source_level α κ θ τ level hα hακ hτ hτθ hθ hmargin half hαlevel hsource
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


#print axioms conditioned_paper_uniform_second_of_integer_source_level
#print axioms paper_selected_second_lower_from_integer_source_level
#print axioms paper_block_positive_gap_from_integer_source_level
#print axioms paper_block_positive_gap_from_integer_source_and_mixed_level
#print axioms paper_block_positive_gap_from_weight_budget_level
#print axioms paper_block_positive_gap_of_integer_source_level
#print axioms paper_block_missed_fraction_of_integer_source_level
end PrimeShifts
