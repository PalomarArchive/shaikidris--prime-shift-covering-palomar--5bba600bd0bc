module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Finset.Powerset
@[expose] public section

/-!
# Variance for partner counts from one common list

The draw space is finite. The event for each prime is a subset of this
same space. A relative upper bound for two different sources suffices.
No independence of their partner counts is assumed.
-/

namespace PrimeShifts
open Finset

variable {α β : Type*} [DecidableEq β]

/-- Number of sources whose event holds for the common draw. -/
noncomputable def partnerCell (A : Finset α) (E : α → Finset β) (j : β) : ℝ :=
  ((A.filter (fun p => j ∈ E p)).card : ℝ)

private theorem partnerCell_eq (A : Finset α) (E : α → Finset β) (j : β) :
    partnerCell A E j = ∑ p ∈ A, if j ∈ E p then (1:ℝ) else 0 := by
  rw [← sum_filter]
  simp [partnerCell]

/-- Double counting with the exact marginals of the common draw. -/
theorem sum_partnerCell (A : Finset α) (J : Finset β) (E : α → Finset β)
    (hE : ∀ p ∈ A, E p ⊆ J) :
    ∑ j ∈ J, partnerCell A E j = ∑ p ∈ A, ((E p).card : ℝ) := by
  simp_rw [partnerCell_eq]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter, show J.filter (fun j => j ∈ E p) = E p by
    ext j
    exact mem_filter.trans (and_iff_right_of_imp (fun h => hE p hp h))]
  simp

/-- Pair incidences include the diagonal, where the intersection is E p. -/
theorem sum_partnerCell_sq (A : Finset α) (J : Finset β) (E : α → Finset β)
    (hE : ∀ p ∈ A, E p ⊆ J) :
    ∑ j ∈ J, (partnerCell A E j)^2 =
      ∑ p ∈ A, ∑ q ∈ A, ((E p ∩ E q).card : ℝ) := by
  simp_rw [partnerCell_eq, sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  have he : J.filter (fun j => j ∈ E p ∧ j ∈ E q) = E p ∩ E q := by
    ext j
    simp only [mem_filter, mem_inter]
    exact and_iff_right_of_imp (fun h => hE p hp h.1)
  rw [← he, ← sum_boole]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ E p <;> simp [hj]

/-- Unnormalized variance about the exact mean μ. This form also
covers an empty draw space or an empty family of good sources. -/
theorem partnerCell_variance_le (A : Finset α) (J : Finset β) (E : α → Finset β)
    (μ δ : ℝ) (hδ : 0 ≤ δ) (hE : ∀ p ∈ A, E p ⊆ J)
    (hμ : ∑ p ∈ A, ((E p).card : ℝ) = J.card * μ)
    (hpairs : ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      (J.card : ℝ) * (E p ∩ E q).card ≤ (1 + δ) * (E p).card * (E q).card) :
    ∑ j ∈ J, (partnerCell A E j - μ)^2 ≤ J.card * (μ + δ * μ^2) := by
  classical
  by_cases hz : J = ∅
  · simp [hz]
  have hJ : 0 < (J.card : ℝ) := by exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr hz))
  have hsingle (p : α) (hp : p ∈ A) :
      (J.card : ℝ) * ∑ q ∈ A, ((E p ∩ E q).card : ℝ) ≤
        J.card * ((E p).card : ℝ) + (1+δ) * (E p).card * (J.card * μ) := by
    rw [← hμ, mul_sum, mul_sum]
    calc
      _ ≤ ∑ q ∈ A, ((if p = q then J.card * ((E p).card : ℝ) else 0) +
            (1+δ) * (E p).card * (E q).card) := by
          apply sum_le_sum
          intro q hq
          by_cases he : p = q
          · subst q
            simp only [inter_self, ite_true]
            exact le_add_of_nonneg_right (by positivity)
          · simpa [he] using hpairs p hp q hq he
      _ = _ := by rw [sum_add_distrib]; simp [hp]
  have hsq : ∑ j ∈ J, (partnerCell A E j)^2 ≤
      J.card * (μ + (1+δ) * μ^2) := by
    apply le_of_mul_le_mul_left _ hJ
    rw [sum_partnerCell_sq A J E hE, mul_sum]
    refine (sum_le_sum hsingle).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum, hμ]
    exact le_of_eq (by ring)
  simp_rw [sub_sq]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_partnerCell A J E hE, hμ, sum_const, nsmul_eq_mul]
  linarith only [hsq]

end PrimeShifts
