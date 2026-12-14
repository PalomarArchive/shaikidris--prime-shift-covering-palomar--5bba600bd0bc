module
public import LargeRadiusHalfFourth
public import ProgressionHalfAssembled
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The large-radius right-half fourth moment follows from the real-half
von Mangoldt discrepancy savings at the four-block divisor cutoff. -/
theorem right_half_fourth_moment_of_real_mangoldt
    (M : ℕ) (w χ : ℝ → ℝ) (ρ σ θ τ B : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hτ : 0 < τ) (hτθ : τ < θ)
    (hmargin : σ+1/2 < τ) (hθ : θ ≤ 1) (hB : 0 ≤ B)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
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
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop,
      let X := rightHalfStart θ L
      let Y := rightHalfLength θ L
      let P := (Finset.Ioc X (X+Y)).filter Nat.Prime
      |(∑ n ∈ P, Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^4) / (Y:ℝ)| ≤ H := by
  have hστ : σ < θ := by linarith
  apply right_half_fourth_moment_radius_budget M w χ ρ σ θ B hρ hgap hστ hθ hB hw hwcompact hχ hcut J D hD hbudget hshifts
  intro T
  refine ⟨1,?_⟩
  have hN : ∀ᶠ L : ℝ in atTop, (((⌈Real.exp (ρ*L)⌉₊)^4:ℕ):ℝ) ≤ Real.exp (σ*L) := by
    filter_upwards [rounded_four_divisor_level_bounds ρ σ hρ hgap] with L h
    exact h.2.2
  have hs := rounded_half_prime_finite_saving_of_real_mangoldt σ θ τ hθ hτ hτθ hmargin T
    (fun L => (⌈Real.exp (ρ*L)⌉₊)^4) hN (hReal T)
  filter_upwards [hs] with L hs
  simpa only [primesInBlock, ← Nat.cast_add, Nat.floor_natCast, one_mul] using hs

#print axioms right_half_fourth_moment_of_real_mangoldt
end PrimeShifts
