module
public import ProgressionHalfAssembled
public import MomentIntervalSecond
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The rounded right-half second-moment asymptotic follows from the real
right-half von Mangoldt savings and the displayed geometric conditions. -/
theorem rounded_half_second_moment_twoL_of_real_mangoldt
    (σ θ τ : ℝ) (hθ : θ ≤ 1) (hτ0 : 0 < τ) (hτ : τ < θ) (hmargin : σ + 1/2 < τ)
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ B : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (J : ℝ → Finset ℤ) (N : ℝ → ℕ) (D : ℝ → ℤ)
    (hcutoff : ∀ᶠ L : ℝ in atTop, ((N L * N L:ℕ):ℝ) ≤ Real.exp (σ*L))
    (hsep : ∀ᶠ L : ℝ in atTop, D L < (rightHalfStart θ L:ℤ))
    (hdata : ∀ᶠ L : ℝ in atTop,
      MomentIntervalInput ρ C₀ B L (J L) (D L) (N L) (rightHalfStart θ L) (rightHalfLength θ L)
        (primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)) (2*L))
    (hReal : ∀ j ≤ M, ∀ k ≤ M, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (N L * N L),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^(2*(j+k+1)+3+⌈((2:ℝ)^(j+k))^2⌉₊)) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ primesInBlock (rightHalfStart θ L) (rightHalfLength θ L),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) / (rightHalfLength θ L:ℝ) -
      ∑ j ∈ Finset.range (M+1),
        momentClassCoefficient (J L) (⌊Real.log (D L:ℝ)/4⌋₊) j L *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)) atTop (𝓝 0) := by
  apply radius_second_moment_of_separated_interval_saving M w χ ρ r C₀ B
    hρ hr hC₀ hB hw hwcompact hχ hcut hvanish J N
    (rightHalfStart θ) (rightHalfLength θ)
    (fun L => primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)) D (fun L => 2*L)
    ((tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ) < 2)).mpr tendsto_id) hsep hdata
  intro j hj k hk
  let T : ℕ := 2*(j+k+1)+3+⌈((2:ℝ)^(j+k))^2⌉₊
  have hlim := rounded_half_prime_saving_of_real_mangoldt σ θ τ hθ hτ0 hτ hmargin
    T (fun L => N L*N L) hcutoff (hReal j hj k hk)
  have hsmall := hlim.eventually (eventually_lt_nhds (show (0:ℝ) < 1/(2:ℝ)^T by positivity))
  filter_upwards [hsmall,hdata,eventually_ge_atTop (1:ℝ)] with L hs hd hL
  have hY : (0:ℝ) < rightHalfLength θ L := by
    have hy : 0 < rightHalfLength θ L := by
      have h1 := hd.cutoffLarge
      have h2 := hd.cutoffInInterval
      omega
    exact_mod_cast hy
  have hLpos : (0:ℝ) < L := by linarith
  have hp : (0:ℝ) < L^T := pow_pos hLpos _
  have htwo : (0:ℝ) < (2:ℝ)^T := by positivity
  have hs' : ((∑ q ∈ squarefreeCorrelationModuli (N L*N L),
        maxReducedProgressionError (primesInBlock (rightHalfStart θ L) (rightHalfLength θ L))
          (rightHalfLength θ L) q) * L^T) / (rightHalfLength θ L:ℝ) < 1/(2:ℝ)^T := by
    convert hs using 1 <;> ring
  apply (le_div_iff₀ (pow_pos (show (0:ℝ) < 2*L by positivity) T)).2
  rw [mul_pow]
  have hh := (div_lt_div_iff₀ hY htwo).mp hs'
  nlinarith

#print axioms rounded_half_second_moment_twoL_of_real_mangoldt
end PrimeShifts
