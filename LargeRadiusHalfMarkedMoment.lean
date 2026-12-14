module
public import LargeRadiusMarkedCoefficients
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The actual marked mixed moment on the rounded right half has the
manuscript coefficient expansion, assuming real-half progression savings. -/
theorem right_half_marked_moment_of_real_mangoldt
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ r σ θ τ B : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hgap : (ρ+ρ)+(ρ+ρ) < σ)
    (hθ : θ ≤ 1) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ+1/2 < τ) (hB : 0 ≤ B)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hD : ∀ᶠ L : ℝ in atTop, L^2 ≤ (D L:ℝ))
    (hbudget : ∀ᶠ L : ℝ in atTop,
      ((J L).card:ℝ) ≤ B*L / Real.log (Real.log ((D L:ℝ)/L)))
    (hshifts : ∀ᶠ L : ℝ in atTop,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D L ∧ (∀ a ∈ J L, |a| ≤ D L) ∧ (D L:ℝ) ≤ Real.exp L)
    (hReal : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      (∑ a ∈ J L, (∑ n ∈ primesInBlock (rightHalfStart θ L) (rightHalfLength θ L),
        Real.log n * ((fullPrimeMarker (((n:ℤ)+a).toNat) L G)^2 *
          (simplexDeletedWeight (⌈Real.exp (ρ*L)⌉₊) n M w χ L (J L) a)^2)) /
            (rightHalfLength θ L:ℝ)) -
      ∑ j ∈ Finset.range (M+1), (j+1:ℝ) * markedSquareCoefficient M j w χ G *
        momentClassCoefficient (J L) ⌊Real.log (D L:ℝ)/4⌋₊ (j+1) L) atTop (𝓝 0) := by
  have hστ : σ < θ := by linarith
  obtain ⟨C₀,C,hC₀,hC,hoff,hdiag⟩ := right_half_marked_conditions_of_real
    ρ σ θ τ B hρ hgap hθ hτ hτθ hmargin hB J D hD hbudget hshifts hReal
  obtain ⟨Ksize,hKsize,hK,hsize,haverage⟩ := large_radius_marked_coefficient_inputs B hB J D hD hbudget hshifts
  have hbase := right_half_marker_base_geometry ρ σ θ hρ hgap hστ hθ G hGs J D hshifts
  let N : ℝ → ℕ := fun L => ⌈Real.exp (ρ*L)⌉₊
  let P : ℝ → Finset ℕ := fun L => primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)
  let Y : ℝ → ℝ := fun L => rightHalfLength θ L
  let A : ℝ → ℝ := fun L => C*(Y L)*(2*L)^2
  let E : ℝ → ℕ → ℝ := fun L => maxReducedProgressionError (P L) (Y L)
  let K : ℝ → ℕ := fun L => ⌊Real.log (D L:ℝ)/4⌋₊
  let target : ℝ → ℤ → ℕ → ℕ := fun _ a n => ((n:ℤ)+a).toNat
  apply marked_total_moment_with_class_coefficients M w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs
    C₀ Ksize 16 hC₀ hKsize (by norm_num) J D N P Y A (fun L => 2*L) E 3 target K hK ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hbase] with L hb
    obtain ⟨hL,_,_,hN,hGsupport,_,htarget⟩ := hb
    refine ⟨hL,hN,hGsupport,?_⟩
    intro a ha
    refine ⟨?_,?_⟩
    · intro n hn
      exact (htarget n hn a ha).1
    · intro n hn
      have hh := (htarget n hn a ha).2
      change ((n:ℤ)+a).toNat ≠ 0
      omega
  · filter_upwards [hsize] with L hs
    exact hs.1
  · intro j hj k hk
    exact hoff j k
  · intro j hj
    exact hdiag j
  · intro j hj
    exact haverage j

#print axioms right_half_marked_moment_of_real_mangoldt
end PrimeShifts
