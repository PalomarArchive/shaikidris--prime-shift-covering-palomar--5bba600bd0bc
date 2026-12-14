module
public import PrimeTargetCompositeBridge
public import PrimeShifts.MomentOrder
public import PrimeShifts.SignedHolderCoverage

@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Prime supply makes the exact source block eventually nonempty. -/
theorem prime_block_positive_of_supply (θ : ℝ) (hsupply : ShortIntervalPrimeSupply θ) :
    ∀ᶠ L : ℝ in atTop,
      (0:ℝ) < (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  obtain ⟨c,hc,hs⟩ := hsupply
  have hsup := Real.tendsto_exp_atTop.eventually hs
  filter_upwards [hsup,eventually_ge_atTop (1:ℝ)] with L hp hL
  have hLpos : 0 < L := by linarith
  have hprime : c*(Real.exp (θ*L)/L) ≤
      ((primesInBlock (Real.exp L) (Real.exp (θ*L))).card:ℝ) := by
    simpa only [Real.log_exp,Real.rpow_def_of_pos (Real.exp_pos L),mul_comm] using hp
  exact (mul_pos hc (div_pos (Real.exp_pos _) hLpos)).trans_le hprime

/-- Transfer the radius-dependent divergent-budget obstruction to composite
targets; prime supply and the nonprime bound are explicit inputs. -/
theorem divergent_budget_composite_from_nonprime
    (θ C δ : ℝ) (hθ : 0 < θ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hsupply : ShortIntervalPrimeSupply θ) (d : ℝ → ℝ)
    (hd : Tendsto (fun L : ℝ => d L/L) atTop atTop)
    (hcap : ∀ᶠ L : ℝ in atTop, d L ≤ Real.exp L)
    (hmiss : ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      AdmissibleShifts (d L) H →
      (H.card:ℝ) * Real.log (Real.log (d L/L)) / L ≤ C →
      δ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \ coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
        (primesInBlock (Real.exp L) (Real.exp (θ*L))).card) :
    ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      AdmissibleShifts (d L) H →
      (H.card:ℝ) * Real.log (Real.log (d L/L)) / L ≤ C →
      δ/2 ≤ ((compositeTargetSources (primesInBlock (Real.exp L) (Real.exp (θ*L))) H).card:ℝ) /
        (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  have hsmall := linear_shift_budget_negligible_of_prime_supply θ C δ hθ hC hδ hsupply
  have hP := prime_block_positive_of_supply θ hsupply
  have hdouble := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hd
  filter_upwards [hmiss,hsmall,hP,hcap,hdouble.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℝ)] with L hm he hp hc hg hL H hH hb
  have hLpos : 0 < L := by linarith
  simp only [Function.comp_apply] at hg
  have hbound := (div_le_iff₀ hLpos).mp hb
  have hcard : (H.card:ℝ) ≤ C*L := by
    have hn : (0:ℝ) ≤ H.card := by positivity
    nlinarith
  exact composite_target_fraction_of_missed_fraction (Real.exp L) (Real.exp (θ*L)) (d L) δ H
    hc hH hp (hm H hH hb) (he H hcard)

/-- Transfer the bounded-radius obstruction to composite targets for every
admissible list, using its elementary cardinality bound. -/
theorem bounded_budget_composite_from_nonprime
    (θ B δ : ℝ) (hθ : 0 < θ) (hB : 0 < B) (hδ : 0 < δ)
    (hsupply : ShortIntervalPrimeSupply θ)
    (hmiss : ∀ᶠ L : ℝ in atTop, ∀ D : ℝ, D/L ≤ B → ∀ H : Finset ℤ,
      AdmissibleShifts D H →
      δ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \ coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
        (primesInBlock (Real.exp L) (Real.exp (θ*L))).card) :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℝ, 1 ≤ D → D/L ≤ B → ∀ H : Finset ℤ,
      AdmissibleShifts D H →
      δ/2 ≤ ((compositeTargetSources (primesInBlock (Real.exp L) (Real.exp (θ*L))) H).card:ℝ) /
        (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  have hsmall := linear_shift_budget_negligible_of_prime_supply θ (2*B) δ hθ (by positivity) hδ hsupply
  have hP := prime_block_positive_of_supply θ hsupply
  have hexp : Tendsto (fun L : ℝ => Real.exp L/L) atTop atTop := by
    simpa only [pow_one] using Real.tendsto_exp_div_pow_atTop 1
  filter_upwards [hmiss,hsmall,hP,hexp.eventually_ge_atTop B,eventually_ge_atTop (1:ℝ)] with L hm he hp hx hL D hD hb H hH
  have hLpos : 0 < L := by linarith
  have hDr : D ≤ B*L := (div_le_iff₀ hLpos).mp hb
  have hXL : B*L ≤ Real.exp L := (le_div_iff₀ hLpos).mp hx
  have hcap : D ≤ Real.exp L := hDr.trans hXL
  have hnat := admissible_natAbs_bound D (by linarith) H hH
  have hcardNat := signed_card_le_twice_radius H ⌊D⌋₊ hnat
  have hcardReal : (H.card:ℝ) ≤ 2*(⌊D⌋₊:ℝ) := by exact_mod_cast hcardNat
  have hcard : (H.card:ℝ) ≤ (2*B)*L := by
    have hf := Nat.floor_le (show 0 ≤ D by linarith)
    nlinarith
  exact composite_target_fraction_of_missed_fraction (Real.exp L) (Real.exp (θ*L)) D δ H
    hcap hH hp (hm D hb H hH) (he H hcard)

#print axioms prime_block_positive_of_supply
#print axioms divergent_budget_composite_from_nonprime
#print axioms bounded_budget_composite_from_nonprime
end PrimeShifts
