module
public import PrimeTargetUnitExceptions
public import PrimeTargetListNegligible

@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- A uniform nonprime missed-fraction estimate for linear-size lists
implies a composite-target estimate, using positive prime supply. -/
theorem composite_targets_from_uniform_nonprime_misses
    (θ C δ : ℝ) (hθ : 0 < θ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hsupply : ShortIntervalPrimeSupply θ)
    (hmiss : ∀ᶠ L : ℝ in atTop, ∀ D : ℝ, D ≤ Real.exp L → ∀ H : Finset ℤ,
      AdmissibleShifts D H → (H.card:ℝ) ≤ C*L →
      δ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \ coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
        (primesInBlock (Real.exp L) (Real.exp (θ*L))).card) :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℝ, D ≤ Real.exp L → ∀ H : Finset ℤ,
      AdmissibleShifts D H → (H.card:ℝ) ≤ C*L →
      δ/2 ≤ ((compositeTargetSources (primesInBlock (Real.exp L) (Real.exp (θ*L))) H).card:ℝ) /
        (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  have hsmall := linear_shift_budget_negligible_of_prime_supply θ C δ hθ hC hδ hsupply
  obtain ⟨c,hc,hs⟩ := hsupply
  have hsup := Real.tendsto_exp_atTop.eventually hs
  filter_upwards [hmiss,hsmall,hsup,eventually_ge_atTop (1:ℝ)] with L hm he hp hL D hD H hH hcard
  have hLpos : 0 < L := by linarith
  have hprime : c*(Real.exp (θ*L)/L) ≤
      ((primesInBlock (Real.exp L) (Real.exp (θ*L))).card:ℝ) := by
    simpa only [Real.log_exp,Real.rpow_def_of_pos (Real.exp_pos L),mul_comm] using hp
  have hP : (0:ℝ) < (primesInBlock (Real.exp L) (Real.exp (θ*L))).card :=
    (mul_pos hc (div_pos (Real.exp_pos _) hLpos)).trans_le hprime
  exact composite_target_fraction_of_missed_fraction (Real.exp L) (Real.exp (θ*L)) D δ H
    hD hH hP (hm D hD H hH hcard) (he H hcard)

/-- The same transfer for any list eligibility predicate that implies a
linear-in-log budget, including the paper's radius-dependent budget. -/
theorem composite_targets_from_eligible_nonprime_misses
    (θ C δ : ℝ) (hθ : 0 < θ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hsupply : ShortIntervalPrimeSupply θ) (Q : ℝ → ℝ → Finset ℤ → Prop)
    (hlinear : ∀ᶠ L : ℝ in atTop, ∀ D : ℝ, ∀ H : Finset ℤ,
      Q L D H → (H.card:ℝ) ≤ C*L)
    (hmiss : ∀ᶠ L : ℝ in atTop, ∀ D : ℝ, D ≤ Real.exp L → ∀ H : Finset ℤ,
      AdmissibleShifts D H → Q L D H →
      δ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \ coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
        (primesInBlock (Real.exp L) (Real.exp (θ*L))).card) :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℝ, D ≤ Real.exp L → ∀ H : Finset ℤ,
      AdmissibleShifts D H → Q L D H →
      δ/2 ≤ ((compositeTargetSources (primesInBlock (Real.exp L) (Real.exp (θ*L))) H).card:ℝ) /
        (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  have hsmall := linear_shift_budget_negligible_of_prime_supply θ C δ hθ hC hδ hsupply
  obtain ⟨c,hc,hs⟩ := hsupply
  have hsup := Real.tendsto_exp_atTop.eventually hs
  filter_upwards [hmiss,hlinear,hsmall,hsup,eventually_ge_atTop (1:ℝ)] with L hm hl he hp hL D hD H hH hQ
  have hLpos : 0 < L := by linarith
  have hprime : c*(Real.exp (θ*L)/L) ≤
      ((primesInBlock (Real.exp L) (Real.exp (θ*L))).card:ℝ) := by
    simpa only [Real.log_exp,Real.rpow_def_of_pos (Real.exp_pos L),mul_comm] using hp
  have hP : (0:ℝ) < (primesInBlock (Real.exp L) (Real.exp (θ*L))).card :=
    (mul_pos hc (div_pos (Real.exp_pos _) hLpos)).trans_le hprime
  exact composite_target_fraction_of_missed_fraction (Real.exp L) (Real.exp (θ*L)) D δ H
    hD hH hP (hm D hD H hH hQ) (he H (hl D H hQ))

#print axioms composite_targets_from_eligible_nonprime_misses
#print axioms composite_targets_from_uniform_nonprime_misses
end PrimeShifts
