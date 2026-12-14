module
public import ConditionedPaperIntegerSource
public import SmallRadiusClassLower
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The actual paper-block second moments have the common lower bound needed
by the prime-hit gap, under the same integer source-window input. -/
theorem paper_selected_second_lower_from_integer_source
    (θ : ℝ) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ : ℝ → ℝ)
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
  have he := conditioned_paper_uniform_second_of_integer_source θ hθlow hθ M w χ η r hη hr hlevel hwindow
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

#print axioms paper_selected_second_lower_from_integer_source
end PrimeShifts
