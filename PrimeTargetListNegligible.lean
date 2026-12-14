module
public import PrimeShifts.Definitions
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- A linear-in-log shift budget is negligible against a block with the
usual positive short-interval prime-supply lower bound. -/
theorem linear_shift_budget_negligible_of_prime_supply
    (θ C δ : ℝ) (hθ : 0 < θ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hsupply : ShortIntervalPrimeSupply θ) :
    ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      (H.card:ℝ) ≤ C*L →
      (H.card:ℝ) ≤ (δ/2) * (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  obtain ⟨c,hc,hs⟩ := hsupply
  have hcomp : Tendsto (fun L : ℝ => θ*L) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hθ).mpr tendsto_id
  have hexp : Tendsto (fun L : ℝ => Real.exp (θ*L)/(θ*L)^2) atTop atTop := by
    simpa only [Function.comp_def] using (Real.tendsto_exp_div_pow_atTop 2).comp hcomp
  let K : ℝ := (2*C+1)/(δ*c*θ^2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hsup := Real.tendsto_exp_atTop.eventually hs
  filter_upwards [hsup,hexp.eventually_ge_atTop K,eventually_ge_atTop (1:ℝ)] with L hsL he hL H hH
  have hLpos : 0 < L := by linarith
  have hθL : 0 < θ*L := mul_pos hθ hLpos
  have hprime : c*(Real.exp (θ*L)/L) ≤
      ((primesInBlock (Real.exp L) (Real.exp (θ*L))).card:ℝ) := by
    simpa only [Real.log_exp,Real.rpow_def_of_pos (Real.exp_pos L),mul_comm] using hsL
  have hbase := (le_div_iff₀ (pow_pos hθL 2)).mp he
  have hfac : 0 < δ*c := mul_pos hδ hc
  have hmul := mul_le_mul_of_nonneg_left hbase hfac.le
  have hid : (δ*c) * (K*(θ*L)^2) = (2*C+1)*L^2 := by
    dsimp [K]
    field_simp
  rw [hid] at hmul
  have hlinear : 2*C*L ≤ δ*c*(Real.exp (θ*L)/L) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hLpos).2
    have hsquare : 0 ≤ L^2 := sq_nonneg L
    nlinarith
  have hprime' := mul_le_mul_of_nonneg_left hprime hδ.le
  have hcard : C*L ≤ (δ/2)*((primesInBlock (Real.exp L) (Real.exp (θ*L))).card:ℝ) := by
    nlinarith
  exact hH.trans hcard

#print axioms linear_shift_budget_negligible_of_prime_supply
end PrimeShifts
