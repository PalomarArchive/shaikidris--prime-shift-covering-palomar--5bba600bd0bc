module
public import ProgressionDyadicEndpoint
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Any fixed logarithmic saving for the von Mangoldt progression sum
transfers to prime-only weights on the manuscript block, provided the
cutoff has exponent σ<θ−1/2. The distribution estimate is an input. -/
theorem prime_progression_saving_of_mangoldt_saving
    (σ θ : ℝ) (hθ : θ ≤ 1) (hmargin : σ + 1/2 < θ) (k : ℕ)
    (N : ℝ → ℕ) (hN : ∀ᶠ L : ℝ in atTop, (N L:ℝ) ≤ Real.exp (σ*L))
    (hMangoldt : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (N L),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) / Real.exp (θ*L)) * L^k)
      atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (N L),
        maxReducedProgressionError (primesInBlock (Real.exp L) (Real.exp (θ*L))) (Real.exp (θ*L)) q) /
        Real.exp (θ*L)) * L^k) atTop (𝓝 0) := by
  have hpowers := prime_power_cost_manuscript_block_tendsto_zero σ θ hθ hmargin k N hN
  have hupper := hMangoldt.add hpowers
  simp only [zero_add] at hupper
  apply squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    apply mul_nonneg
    · apply div_nonneg ?_ (Real.exp_pos _).le
      exact Finset.sum_nonneg (fun q hq => maxReducedProgressionError_nonneg _ _ _)
    · exact pow_nonneg (by linarith) _
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    have hxy : 1 ≤ Real.exp L + Real.exp (θ*L) := by
      have h1 : (1:ℝ) ≤ Real.exp L := by
        simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ L by linarith)
      have h2 := Real.exp_pos (θ*L)
      linarith
    have hh := squarefree_prime_error_sum_le_mangoldt_cutoff (Real.exp L) (Real.exp (θ*L)) (N L) hxy
    have hh' := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hh (Real.exp_pos (θ*L)).le) (pow_nonneg (by linarith : 0 ≤ L) k)
    simpa only [add_div, add_mul] using hh'

#print axioms prime_progression_saving_of_mangoldt_saving
end PrimeShifts
