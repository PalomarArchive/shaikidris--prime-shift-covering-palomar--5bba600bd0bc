module
public import LargeRadiusHalfSecondGeometry
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The large-radius right-half second moment uses the correct 2L envelope
and follows from the real-half progression saving at the pair cutoff. -/
theorem right_half_second_moment_of_real_mangoldt
    (σ θ τ ρ r B : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hθ : θ ≤ 1) (hτ : 0 < τ)
    (hτθ : τ < θ) (hmargin : σ+1/2 < τ) (hB : 0 ≤ B)
    (M : ℕ) (w χ : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hD : ∀ᶠ L : ℝ in atTop, L^2 ≤ (D L:ℝ))
    (hbudget : ∀ᶠ L : ℝ in atTop,
      ((J L).card:ℝ) ≤ B*L / Real.log (Real.log ((D L:ℝ)/L)))
    (hshifts : ∀ᶠ L : ℝ in atTop,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D L ∧ (∀ a ∈ J L, |a| ≤ D L) ∧ (D L:ℝ) ≤ Real.exp L)
    (hReal : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (ρ*L)⌉₊ * ⌈Real.exp (ρ*L)⌉₊),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ primesInBlock (rightHalfStart θ L) (rightHalfLength θ L),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) / (rightHalfLength θ L:ℝ) -
      ∑ j ∈ Finset.range (M+1),
        momentClassCoefficient (J L) (⌊Real.log (D L:ℝ)/4⌋₊) j L *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)) atTop (𝓝 0) := by
  have hστ : σ < θ := by linarith
  obtain ⟨C₀,hC₀,hsep,hdata⟩ := right_half_second_moment_data_twoL ρ σ θ B hρ hgap hστ hθ hB J D hD hbudget hshifts
  have hcutoff : ∀ᶠ L : ℝ in atTop,
      (((⌈Real.exp (ρ*L)⌉₊ * ⌈Real.exp (ρ*L)⌉₊:ℕ):ℝ)) ≤ Real.exp (σ*L) := by
    filter_upwards [rounded_divisor_level_bounds ρ σ hρ (by linarith)] with L h
    exact h.2.2
  apply rounded_half_second_moment_twoL_of_real_mangoldt σ θ τ hθ hτ hτθ hmargin M w χ ρ r C₀ B
    hρ hr hC₀ hB hw hwcompact hχ hcut hvanish J (fun L => ⌈Real.exp (ρ*L)⌉₊) D hcutoff hsep hdata
  intro j hj k hk
  exact hReal (2*(j+k+1)+3+⌈((2:ℝ)^(j+k))^2⌉₊)

#print axioms right_half_second_moment_of_real_mangoldt
end PrimeShifts
