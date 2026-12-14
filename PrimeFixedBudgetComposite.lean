module
public import PrimeTargetUnitExceptions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! # Finite transfer from one-shift hit bounds to composite targets -/

namespace PrimeShifts
open Finset

/-- Each prime covered by a signed list belongs to a single-shift hit
set for some element of the list. Targets may lie outside the block. -/
theorem coveredPrimes_card_le_sum_singletons (X Y : ℝ) (H : Finset ℤ) :
    (coveredPrimes X Y H).card ≤ ∑ h ∈ H, (coveredPrimes X Y {h}).card := by
  classical
  have hsub : coveredPrimes X Y H ⊆ H.biUnion (fun h => coveredPrimes X Y {h}) := by
    intro p hp
    obtain ⟨hp,h,hh,hpPos,hpPrime⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨h,hh,mem_filter.mpr ⟨hp,h,mem_singleton_self h,hpPos,hpPrime⟩⟩
  exact (card_le_card hsub).trans card_biUnion_le

/-- A uniform bound for single shifts gives a quantitative composite
fraction at a prescribed integer budget. At most one source per shift
can have target equal to one. -/
theorem composite_fraction_ge_one_sub_budget_mul
    (X Y D b : ℝ) (H : Finset ℤ) (k : ℕ)
    (hD : D ≤ X) (hH : AdmissibleShifts D H) (hk : H.card ≤ k)
    (hP : (0:ℝ) < (primesInBlock X Y).card) (hb : 0 ≤ b)
    (hSingle : ∀ h ∈ H, ((coveredPrimes X Y {h}).card:ℝ) ≤
      b*(primesInBlock X Y).card) :
    1-(k:ℝ)*b-(k:ℝ)/(primesInBlock X Y).card ≤
      ((compositeTargetSources (primesInBlock X Y) H).card:ℝ)/(primesInBlock X Y).card := by
  classical
  let P := primesInBlock X Y
  let A := coveredPrimes X Y H
  let G := compositeTargetSources P H
  have hcov : A ⊆ P := filter_subset _ _
  have hcover : (A.card:ℝ) ≤ (k:ℝ)*(b*P.card) := by
    calc
      _ ≤ ∑ h ∈ H, ((coveredPrimes X Y {h}).card:ℝ) := by
        exact_mod_cast coveredPrimes_card_le_sum_singletons X Y H
      _ ≤ ∑ _h ∈ H, b*(P.card:ℝ) := sum_le_sum hSingle
      _ = (H.card:ℝ)*(b*P.card) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (mul_nonneg hb hP.le)
  have hcount : ((P \ A).card:ℝ)+(A.card:ℝ) = P.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hcov
  have hex : ((P \ A).card:ℝ) ≤ (G.card:ℝ)+(H.card:ℝ) := by
    exact_mod_cast missed_count_le_composite_count_add_shifts X Y H
      (block_shifted_targets_positive X Y D H hD hH)
  have hbudget : (H.card:ℝ) ≤ (k:ℝ) := Nat.cast_le.mpr hk
  apply (le_div_iff₀ hP).mpr
  change (1-(k:ℝ)*b-(k:ℝ)/(P.card:ℝ))*(P.card:ℝ) ≤ (G.card:ℝ)
  have he : ((k:ℝ)/(P.card:ℝ))*(P.card:ℝ) = k := div_mul_cancel₀ _ hP.ne'
  nlinarith only [hcover,hcount,hex,hbudget,he]

end PrimeShifts
