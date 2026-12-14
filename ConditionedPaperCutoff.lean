module
public import ConditionedRelativeBudget
public import CorrelationRealRight
public import SmallRadiusCutoffMargin
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- The paper's single divisor cutoff times the small-radius primorial fits
under any strictly larger exponential cutoff. -/
theorem paper_conditioned_cutoff_fits
    (σ ρ σ' θ τ : ℝ) (hσ : 0 < σ) (hσρ : σ < ρ) (hρσ' : ρ < σ')
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1) :
    ∀ᶠ L : ℝ in atTop,
      paperCorrelationCutoff σ L * primorial (smallRadiusCutoff L) ≤
        paperCorrelationCutoff σ' L := by
  have hδ : 0 < σ'-ρ := by linarith
  filter_upwards [rounded_full_correlation_geometry σ ρ θ τ hσ hσρ hτ hτθ hθ,
    small_radius_primorial_subexponential (σ'-ρ) hδ] with L hN hW
  have hm := mul_le_mul hN.1 hW (by positivity : (0:ℝ) ≤ primorial (smallRadiusCutoff L))
    (Real.exp_pos _).le
  have heq : Real.exp (ρ*L)*Real.exp ((σ'-ρ)*L) = Real.exp (σ'*L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hh : ((paperCorrelationCutoff σ L * primorial (smallRadiusCutoff L):ℕ):ℝ) ≤
      (paperCorrelationCutoff σ' L:ℝ) := by
    calc
      _ ≤ Real.exp (ρ*L)*Real.exp ((σ'-ρ)*L) := by simpa only [Nat.cast_mul,paperCorrelationCutoff] using hm
      _ = Real.exp (σ'*L) := heq
      _ ≤ _ := Nat.le_ceil _
  exact_mod_cast hh

#print axioms paper_conditioned_cutoff_fits
end PrimeShifts
