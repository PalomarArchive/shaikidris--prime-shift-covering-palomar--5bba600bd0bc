module
public import LargeRadiusHalfPositiveGap
public import LargeRadiusHalfFourthRealSaving
public import MomentHitCoverage
public import MomentAtomProgression
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- A positive fraction of the actual right-half prime sources are missed,
under the real-half distribution and explicit test hypotheses. -/
theorem right_half_missed_fraction_of_real_mangoldt
    (M : ℕ) (w χ G g : ℝ → ℝ) (ρ r σ θ τ B β Λ C Lip : ℝ)
    (hM : 0 < M) (hρ : 0 < ρ) (hr : 0 < r) (hβ : 0 < β) (hΛ : 0 < Λ)
    (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hθ : θ ≤ 1) (hτ : 0 < τ) (hτθ : τ < θ)
    (hmargin : σ+1/2 < τ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hLip : 0 ≤ Lip) (hcbudget : 4*C ≤ Λ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hχbound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hone : ∀ x, |x| ≤ β → χ x = 1)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) (hG0 : G 0 = 1)
    (hg : ∀ u, 0 ≤ g u) (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgv : ∃ r : ℝ, 0 < r ∧ ∀ u, u < r → g u = 0) (hgzero : ∀ u, u < 0 → g u = 0)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hgmoment : (∫ u, u*(g u)^2) < β/2)
    (hlip : ∀ s t, |χ s - χ t| ≤ Lip * |s-t|)
    (hwformula : w = fun u => (M:ℝ)/Real.sqrt Λ*g ((M:ℝ)*u))
    (hcoefficient : (∫ x : ℝ in Ioi 0, (deriv G x)^2) *
      (C * (((Lip / ((M:ℝ)*Real.sqrt Λ)) * ∫ u, |u| * g u)^2 + (1/2:ℝ)^(M/2))) ≤ 1/4)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hD : ∀ᶠ L : ℝ in atTop, L^2 ≤ (D L:ℝ))
    (hbudget : ∀ᶠ L : ℝ in atTop, ((J L).card:ℝ) ≤ B*L / Real.log (Real.log ((D L:ℝ)/L)))
    (hshifts : ∀ᶠ L : ℝ in atTop,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D L ∧ (∀ a ∈ J L, |a| ≤ D L) ∧ (D L:ℝ) ≤ Real.exp L)
    (hclasssize : ∀ᶠ L : ℝ in atTop, 0 < L ∧ (J L).card *
      ((∏ p ∈ primeCutoff ⌊Real.log (D L:ℝ)/4⌋₊, (p:ℝ) / ((p:ℝ)-1)) / L) ≤ C)
    (hReal2 : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (ρ*L)⌉₊ * ⌈Real.exp (ρ*L)⌉₊),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0))
    (hReal4 : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop,
      δ ≤ (((primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)) \ coveredPrimes (rightHalfStart θ L) (rightHalfLength θ L) (J L)).card:ℝ) /
          (primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)).card := by
  have hgapL := right_half_positive_gap_of_real_mangoldt M w χ G g ρ r σ θ τ B β Λ C Lip
    hM hρ hr hβ hΛ hgap hθ hτ hτθ hmargin hB hC hLip hcbudget hw hwcompact hχ hcut
    hχbound hone hvanish hG hGc hGs hG0 hg hgs hgc hgv hgzero hmass hsquare hgmoment
    hlip hwformula hcoefficient J D hD hbudget hshifts hclasssize hReal2 hReal4
  obtain ⟨A,hA,hfourth⟩ := right_half_fourth_moment_of_real_mangoldt M w χ ρ σ θ τ B
    hρ hgap hτ hτθ hmargin hθ hB hw hwcompact hχ hcut J D hD hbudget hshifts hReal4
  have hApos : 0 < A+1 := by linarith
  refine ⟨(1/8:ℝ)^2/(A+1)/4, by positivity, ?_⟩
  have hστ : σ < θ := by linarith
  have hgeom := right_half_four_interval_geometry ρ σ θ hρ hgap hστ hθ
  have hmarker := right_half_marker_base_geometry ρ σ θ hρ hgap hστ hθ G hGs J D hshifts
  have hsave := right_half_marked_error_twoL_of_real ρ σ θ τ hρ hgap hθ hτ hτθ hmargin hReal4 0
  filter_upwards [hgapL,hfourth,hgeom,hmarker,hsave,eventually_ge_atTop (1:ℝ)] with L hg hf hd hm hs hL
  let X : ℕ := rightHalfStart θ L
  let Y : ℕ := rightHalfLength θ L
  let P : Finset ℕ := primesInBlock (X:ℝ) (Y:ℝ)
  let N : ℕ := ⌈Real.exp (ρ*L)⌉₊
  obtain ⟨_,hN4,_,_,_,_,hNY,hXlow,hYX⟩ := hd
  obtain ⟨_,hN,hY,_,_,hprime,htarget⟩ := hm
  have hX : (2:ℝ) ≤ X := by
    have he := Real.add_one_le_exp L
    linarith
  have hsave' : (∑ q ∈ squarefreeCorrelationModuli (N^4), maxReducedProgressionError P Y q) ≤
      (Y:ℝ)/(2*L)^0 := by simpa [N,P,X,Y] using hs
  have hatom := prime_block_atom_bound_of_progression_sum (X:ℝ) (Y:ℝ) (2*L) (N^4) 0
    hX (by simpa [Y] using hY) (by exact_mod_cast hYX) (by linarith) (by dsimp [N]; omega) hsave'
  have hfourth' : (∑ n ∈ P, Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^4) / (Y:ℝ) ≤ A+1 := by
    have hh := (abs_le.mp hf).2
    have heq : P = (Finset.Ioc X (X+Y)).filter Nat.Prime := by
      simp only [P,primesInBlock, ← Nat.cast_add,Nat.floor_natCast]
    rw [heq]
    dsimp [X,Y] at *
    linarith
  have hmom := prime_miss_moments_of_shifted_targets (X:ℝ) (Y:ℝ) L (Y:ℝ) (J L) M w χ
    (fun a n => ((n:ℤ)+a).toNat) (1/8) (A+1) 4
    (by simpa [Y] using hY) (by simpa [P,X,Y] using hprime) (by simpa [P,X,Y] using hatom)
    (by intro n hn a ha; exact (htarget n hn a ha).1) (by simpa [P,X,Y] using hg) hfourth'
  exact primeMissFraction_ge_of_moments (X:ℝ) (Y:ℝ) (J L) (1/8) (A+1) 4
    (by norm_num) hApos (by norm_num) hmom

#print axioms right_half_missed_fraction_of_real_mangoldt
end PrimeShifts
