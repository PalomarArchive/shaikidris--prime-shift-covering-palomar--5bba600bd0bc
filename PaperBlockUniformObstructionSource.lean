module
public import PaperBlockObstructionSource
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Uniform real-block obstruction across every admissible weighted shift set,
conditional on the common source-window estimate and displayed witnesses. -/
theorem paper_block_uniform_missed_fraction_of_integer_source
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
    (D : ℝ → ℤ) (C0pos : 0 < C0)
    (hD : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < 2*θ-8/7 →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k))
 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      (∀ a ∈ H, a ≠ 0 ∧ |a| ≤ D L) →
      (∑ h ∈ H, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C0*L/4 →
      let X := paperBlockStart half θ L
      let Y := paperBlockLength half θ L
      let P := primesInBlock X Y
      δ ≤ ((P \ coveredPrimes X Y H).card:ℝ)/P.card := by
  classical
  let S : ℝ → Finset (Finset ℤ) := fun L =>
    (((Finset.Icc (-(D L)) (D L)).erase 0).powerset).filter
      (fun H => (∑ h ∈ H, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C0*L/4)
  let score : ℝ → Finset ℤ → ℝ := fun L H =>
    let X := paperBlockStart half θ L
    let Y := paperBlockLength half θ L
    let P := primesInBlock X Y
    ((P \ coveredPrimes X Y H).card:ℝ)/P.card
  have hne : ∀ᶠ L : ℝ in atTop, (S L).Nonempty := by
    filter_upwards [hD] with L hL
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    simp only [Finset.sum_empty]
    exact div_nonneg (mul_nonneg C0pos.le hL.1.le) (by norm_num)
  let pick : ℝ → Finset ℤ := fun L =>
    if h : (S L).Nonempty then Classical.choose (Finset.exists_min_image (S L) (score L) h) else ∅
  have hpick : ∀ᶠ L : ℝ in atTop, pick L ∈ S L ∧ ∀ H ∈ S L, score L (pick L) ≤ score L H := by
    filter_upwards [hne] with L hL
    dsimp [pick]
    rw [dif_pos hL]
    exact Classical.choose_spec (Finset.exists_min_image (S L) (score L) hL)
  have hs : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ pick L, a ≠ 0 ∧ |a| ≤ D L := by
    filter_upwards [hD,hpick] with L hd hp
    refine ⟨hd.1, hd.2.1, hd.2.2, ?_⟩
    intro a ha
    have h := Finset.mem_powerset.mp (Finset.mem_filter.mp hp.1).1 ha
    have ⟨ha0,haI⟩ := Finset.mem_erase.mp h
    exact ⟨ha0,abs_le.mpr (Finset.mem_Icc.mp haI)⟩
  have hwts : ∀ᶠ L : ℝ in atTop,
      (∑ h ∈ pick L, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C0*L/4 :=
    hpick.mono (fun L h => (Finset.mem_filter.mp h.1).2)
  obtain ⟨δ,hδ,hbound⟩ := paper_block_missed_fraction_of_integer_source θ hθlow hθ M w χ G half η r hη hr hlevel hwindow
    hw hwcompact hχ hcut hvanish g β Λ hM hβ hΛ hgs hgc hgv hmass hsquare hgmoment hχbound hone hwformula
    C0 B hB hbudget hg hgzero hlip hG0 hG hGc hGs hcoefficient pick D C0pos hs hwts hsource
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hpick,hbound] with L hp hb H hH hweight
  have hmem : H ∈ S L := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, hweight⟩
    intro a ha
    exact Finset.mem_erase.mpr ⟨(hH a ha).1, Finset.mem_Icc.mpr (abs_le.mp (hH a ha).2)⟩
  exact hb.trans (hp.2 H hmem)

#print axioms paper_block_uniform_missed_fraction_of_integer_source
end PrimeShifts
