module
public import ProgressionVariableInterval
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- A short-interval Mangoldt saving supplies the precise doubled-log
prime-error budget, with prime powers removed using the strict exponent gap. -/
theorem prime_progression_two_log_budget
    (σ θ : ℝ) (hmargin : σ + 1/2 < θ) (k : ℕ)
    (N : ℝ → ℕ) (X Y : ℝ → ℝ)
    (hdata : ∀ᶠ L : ℝ in atTop,
      (N L:ℝ) ≤ Real.exp (σ*L) ∧ 1 ≤ X L + Y L ∧
        X L + Y L ≤ 2*Real.exp L ∧ Real.exp (θ*L) ≤ Y L)
    (hMangoldt : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (N L),
        maxMangoldtBlockError (X L) (Y L) q) / Y L) * L^k) atTop (𝓝 0)) :
    ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (N L),
        maxReducedProgressionError (primesInBlock (X L) (Y L)) (Y L) q) ≤
          Y L/(2*L)^k := by
  have hprime := prime_progression_saving_variable_interval σ θ hmargin k N X Y hdata hMangoldt
  have hscaled := hprime.const_mul ((2:ℝ)^k)
  simp only [mul_zero] at hscaled
  have hsmall : ∀ᶠ L : ℝ in atTop,
      (2:ℝ)^k * (((∑ q ∈ squarefreeCorrelationModuli (N L),
        maxReducedProgressionError (primesInBlock (X L) (Y L)) (Y L) q) / Y L) * L^k) < 1 := by
    exact hscaled.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [hsmall,hdata,eventually_ge_atTop (1:ℝ)] with L hs hd hL
  have hY : 0 < Y L := (Real.exp_pos _).trans_le hd.2.2.2
  have hp : 0 < (2*L)^k := by positivity
  apply (le_div_iff₀ hp).2
  have hmul := mul_lt_mul_of_pos_right hs hY
  have heq : ((2:ℝ)^k * (((∑ q ∈ squarefreeCorrelationModuli (N L),
        maxReducedProgressionError (primesInBlock (X L) (Y L)) (Y L) q) / Y L) * L^k)) * Y L =
      (∑ q ∈ squarefreeCorrelationModuli (N L),
        maxReducedProgressionError (primesInBlock (X L) (Y L)) (Y L) q) * (2*L)^k := by
    rw [mul_pow]
    field_simp
    <;> ring
  rw [heq] at hmul
  linarith

#print axioms prime_progression_two_log_budget
end PrimeShifts
