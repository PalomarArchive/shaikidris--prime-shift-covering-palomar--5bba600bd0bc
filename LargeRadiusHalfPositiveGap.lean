module
public import LargeRadiusMomentGapCore
public import MomentClassMass
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The right-half second and marked moments yield a positive prime-hit
gap, conditional on real-half distribution and the displayed test bounds. -/
theorem right_half_positive_gap_of_real_mangoldt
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
    ∀ᶠ L : ℝ in atTop,
      let P := primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)
      (1/8:ℝ) ≤
        (∑ n ∈ P, Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) / (rightHalfLength θ L:ℝ) -
        (∑ n ∈ P, Real.log n * (((J L).filter (fun a => (((n:ℤ)+a).toNat).Prime)).card:ℝ) *
          (fullSimplexDivisorWeight n M w χ L (J L))^2) / (rightHalfLength θ L:ℝ) := by
  let N : ℝ → ℕ := fun L => ⌈Real.exp (ρ*L)⌉₊
  let P : ℝ → Finset ℕ := fun L => primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)
  let Y : ℝ → ℝ := fun L => rightHalfLength θ L
  let K : ℝ → ℕ := fun L => ⌊Real.log (D L:ℝ)/4⌋₊
  let target : ℝ → ℤ → ℕ → ℕ := fun _ a n => ((n:ℤ)+a).toNat
  have hστ : σ < θ := by linarith
  have hgeom := right_half_marker_base_geometry ρ σ θ hρ hgap hστ hθ G hGs J D hshifts
  have hbase : ∀ᶠ L : ℝ in atTop, 0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0) ∧
      (∀ a ∈ J L, (∀ n ∈ P L, (n:ℤ)+a = (target L a n:ℤ)) ∧
        (∀ n ∈ P L, target L a n ≠ 0)) := by
    filter_upwards [hgeom] with L hgL
    obtain ⟨hL,hN,hY,hNexp,hGsup,hsource,htarget⟩ := hgL
    refine ⟨hL,hNexp,hGsup,?_⟩
    intro a ha
    refine ⟨fun n hn => (htarget n hn a ha).1,?_⟩
    intro n hn
    have hh := (htarget n hn a ha).2
    change ((n:ℤ)+a).toNat ≠ 0
    omega
  have hgeometry : ∀ᶠ L : ℝ in atTop, 1 ≤ N L ∧ 0 < Y L ∧
      (∀ n ∈ P L, 1 ≤ n) ∧ (∀ n ∈ P L, ∀ a ∈ J L, N L < target L a n) := by
    filter_upwards [hgeom] with L hgL
    obtain ⟨_,hN,hY,_,_,hsource,htarget⟩ := hgL
    exact ⟨hN,hY,hsource,fun n hn a ha => (htarget n hn a ha).2⟩
  have hsecond := right_half_second_moment_of_real_mangoldt σ θ τ ρ r B hρ hr hgap hθ hτ hτθ hmargin hB M w χ
    hw hwcompact hχ hcut hvanish J D hD hbudget hshifts hReal2
  have hmarked := right_half_marked_moment_of_real_mangoldt M w χ G ρ r σ θ τ B hρ hr hgap hθ hτ hτθ hmargin hB
    hw hwcompact hχ hcut hvanish hG hGc hGs J D hD hbudget hshifts hReal4
  have hlower := actual_second_lower_of_asymptotic M w χ ρ β Λ C hM hβ hΛ g hgs hgc hgv hmass hsquare hgmoment
    hχ hχbound hone hcut hwformula J P Y K hsecond hclasssize (1/16) (by norm_num)
  have hupper := prime_hit_upper_of_marked_asymptotic M w χ G ρ hcut hG0 J N P Y target K hbase hgeometry hmarked (1/16) (by norm_num)
  filter_upwards [hlower,hupper,hclasssize] with L hl hu hc
  have hcancel := marked_class_main_cancellation_bound M hM g χ G Λ Lip ρ hΛ hLip hg hgs hgc
    hgzero hχ hχbound hcut hmass hsquare hlip (J L) (K L) L C hc.1 hC hc.2 hcbudget
  rw [← hwformula] at hcancel
  have hnonneg : 0 ≤ ∑ j ∈ range (M+1), momentClassCoefficient (J L) (K L) j L * ((M:ℝ)/Λ)^j := by
    linarith [moment_class_mass_ge_one (J L) (K L) M L Λ hc.1 hΛ]
  have hupper' : (∑ n ∈ P L, Real.log n * (((J L).filter (fun a => (target L a n).Prime)).card:ℝ) *
      (fullSimplexDivisorWeight n M w χ L (J L))^2) / Y L ≤
      (1/4:ℝ) * (∑ j ∈ range (M+1), momentClassCoefficient (J L) (K L) j L * ((M:ℝ)/Λ)^j) + 1/16 := by
    have hh := mul_le_mul_of_nonneg_right hcoefficient hnonneg
    nlinarith
  exact actual_moment_positive_gap (P L) (J L) M (K L) L Λ (Y L) w χ (fun a n => target L a n)
    hc.1 hΛ (1/4) (1/16) (by norm_num) (by norm_num) hl hupper'

#print axioms right_half_positive_gap_of_real_mangoldt
end PrimeShifts
