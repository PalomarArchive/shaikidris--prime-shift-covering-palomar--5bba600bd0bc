module
public import ProgressionConstantNormalization
@[expose] public section
namespace PrimeShifts
open Filter
open scoped Topology

/-- An all-powers short-interval error bound with arbitrary fixed constants
implies the normalized limit consumed by the density-one theorem. -/
theorem tendsto_normalized_of_arbitrary_power_savings (E Y : ℝ → ℝ)
    (hE : ∀ᶠ L : ℝ in atTop, 0 ≤ E L)
    (hY : ∀ᶠ L : ℝ in atTop, 0 < Y L)
    (hO : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      E L ≤ C * (Y L / L^T)) (T : ℕ) :
    Tendsto (fun L : ℝ => E L / Y L * L^T) atTop (𝓝 0) := by
  have hb := normalize_arbitrary_power_savings E Y (hY.mono fun _ h => h.le) hO (T+1)
  apply squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
  · filter_upwards [hE,hY,eventually_ge_atTop (1:ℝ)] with L he hy hL
    positivity
  · filter_upwards [hb,hY,eventually_ge_atTop (1:ℝ)] with L he hy hL
    have hLp : 0 < L := by linarith
    have hh := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he hy.le)
      (show 0 ≤ L^T by positivity)
    have hid : (Y L / L^(T+1)) / Y L * L^T = L⁻¹ := by
      field_simp
      simp [pow_succ]
    exact hh.trans (le_of_eq hid)

#print axioms tendsto_normalized_of_arbitrary_power_savings
end PrimeShifts
