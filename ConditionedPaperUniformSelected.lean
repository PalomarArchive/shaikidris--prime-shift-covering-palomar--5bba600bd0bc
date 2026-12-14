module
public import ConditionedPaperMaxSecondMoment
public import SmallRadiusSelectedMoment
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Normalized full-block second moment minus its diagonal main term. -/
noncomputable def paperSelectedFullError (M : ℕ) (w χ : ℝ → ℝ) (θ : ℝ)
    (H : ℝ → Finset ℤ) (L : ℝ) (b : ℕ) : ℝ :=
  let W := primorial (smallRadiusCutoff L)
  let J := (H L).filter (shiftGoodInClass W b)
  (∑ n ∈ (primesInBlock (Real.exp L) (Real.exp (θ*L))).filter (fun n => n % W = b),
    Real.log n * (fullSimplexDivisorWeight n M w χ L J)^2) /
    (Real.exp (θ*L) / (Nat.totient W:ℝ)) -
  ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ J L

/-- Normalized right-half second moment minus the same diagonal main term. -/
noncomputable def paperSelectedHalfError (M : ℕ) (w χ : ℝ → ℝ) (θ : ℝ)
    (H : ℝ → Finset ℤ) (L : ℝ) (b : ℕ) : ℝ :=
  let W := primorial (smallRadiusCutoff L)
  let J := (H L).filter (shiftGoodInClass W b)
  (∑ n ∈ (primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2)).filter (fun n => n % W = b),
    Real.log n * (fullSimplexDivisorWeight n M w χ L J)^2) /
    ((Real.exp (θ*L)/2) / (Nat.totient W:ℝ)) -
  ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ J L

/-- Both second-moment errors vanish uniformly over the selected classes. -/
theorem conditioned_paper_uniform_selected_second
    (M : ℕ) (w χ : ℝ → ℝ)
    (η r : ℝ) (hη : 0 < η) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, η ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (σ ρ σ' κ θ τ : ℝ) (hσ : 0 < σ) (hσρ : σ < ρ) (hρσ' : ρ < σ')
    (hσ'κ : σ' < κ) (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (hmargin : κ+1/2 < τ) (hησ : η+η ≤ σ)
    (hFull : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ' L),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
          Real.exp (θ*L)) * L^(2*((M+M)+5)+3+⌈((2:ℝ)^(M+M))^2⌉₊)) atTop (𝓝 0))
    (hHalf : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ' L),
        maxMangoldtBlockError (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^(2*((M+M)+5)+3+⌈((2:ℝ)^(M+M))^2⌉₊)) atTop (𝓝 0))
    (H : ℝ → Finset ℤ) (D : ℝ → ℤ) (C0 : ℝ) (hC0 : 0 ≤ C0)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ (∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L))
    (hselected : ∀ᶠ L : ℝ in atTop, (selectedShiftClasses (H L) L C0).Nonempty) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ b ∈ selectedShiftClasses (H L) L C0,
        |paperSelectedFullError M w χ θ H L b| < ε ∧
        |paperSelectedHalfError M w χ θ H L b| < ε := by
  let C : ℝ → Finset ℕ := fun L => selectedShiftClasses (H L) L C0
  have hselect : ∀ b : ℝ → ℕ, (∀ᶠ L : ℝ in atTop, b L ∈ C L) →
      Tendsto (fun L => paperSelectedFullError M w χ θ H L (b L)) atTop (𝓝 0) ∧
      Tendsto (fun L => paperSelectedHalfError M w χ θ H L (b L)) atTop (𝓝 0) := by
    intro b hb
    let J : ℝ → Finset ℤ := fun L => (H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L))
    have hs : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧
      (∀ x ∈ J L, x ≠ 0) ∧ (∀ x ∈ J L, |x| ≤ D L) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      ((J L).card:ℝ)*(((primorial (smallRadiusCutoff L):ℝ)/
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C0 ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a) := by
      filter_upwards [hstruct,hb] with L h hmem
      have hmem' := Finset.mem_filter.mp hmem
      have hb' : b L < primorial (smallRadiusCutoff L) ∧ (b L).Coprime (primorial (smallRadiusCutoff L)) := by
        simpa [C,selectedShiftClasses,reducedShiftClasses] using hmem'.1
      refine ⟨h.1,h.2.1,h.2.2.1,?_,?_,hb'.1,hb'.2,?_,?_⟩
      · intro a ha
        exact (h.2.2.2 a (Finset.mem_filter.mp ha).1).1
      · intro a ha
        exact (h.2.2.2 a (Finset.mem_filter.mp ha).1).2
      · exact hmem'.2
      · intro a ha
        exact (Finset.mem_filter.mp ha).2
    exact conditioned_paper_second_moment_from_max_savings M w χ η r hη hr hw hwcompact hχ hcut hvanish
      σ ρ σ' κ θ τ hσ hσρ hρσ' hσ'κ hτ hτθ hθ hmargin hησ hFull hHalf J D b C0 hC0 hs
  intro ε hε
  have h1 := selector_tendsto_implies_uniform atTop C (paperSelectedFullError M w χ θ H) hselected
    (fun b hb => (hselect b hb).1) ε hε
  have h2 := selector_tendsto_implies_uniform atTop C (paperSelectedHalfError M w χ θ H) hselected
    (fun b hb => (hselect b hb).2) ε hε
  filter_upwards [h1,h2] with L hf hh
  intro b hb
  exact ⟨hf b hb,hh b hb⟩

#print axioms conditioned_paper_uniform_selected_second
end PrimeShifts
