module
public import PartnerCellVariance
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

/-!
# Simultaneous relative concentration for a shared random list

The exceptional draws are counted on one and the same finite probability
space. The estimate uses only the joint upper bound for distinct sources.
-/

namespace PrimeShifts
open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Adding back all exceptional sources changes any one cell by at most
their number, even when every exceptional source lands in that cell. -/
theorem partnerCell_exceptions (P A : Finset α) (E : α → Finset β) (j : β)
    (hA : A ⊆ P) :
    |partnerCell P E j - partnerCell A E j| ≤ ((P \ A).card : ℝ) := by
  have he : P.filter (fun p => j ∈ E p) \ A.filter (fun p => j ∈ E p) =
      (P \ A).filter (fun p => j ∈ E p) := by ext; simp; tauto
  have hsum := card_sdiff_add_card_eq_card
    (filter_subset_filter (fun p => j ∈ E p) hA)
  rw [he] at hsum
  have hr := congrArg (Nat.cast : ℕ → ℝ) hsum
  rw [Nat.cast_add] at hr
  unfold partnerCell
  rw [← hr, add_sub_cancel_right, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (card_filter_le _ _)

/-- The one-cell failure bound is relative to an arbitrary positive
target T. For the Poisson law T is the total source count times π_j. -/
theorem partnerCell_bad_le (P A : Finset α) (J : Finset β) (E : α → Finset β)
    (T μ δ ε : ℝ) (hA : A ⊆ P) (hT : 0 < T) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hE : ∀ p ∈ A, E p ⊆ J)
    (hμ : ∑ p ∈ A, ((E p).card : ℝ) = J.card * μ)
    (hclose : ((P \ A).card : ℝ) + |μ - T| ≤ ε * T)
    (hpairs : ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      (J.card : ℝ) * (E p ∩ E q).card ≤ (1 + δ) * (E p).card * (E q).card) :
    ((J.filter (fun j => 2*ε < |partnerCell P E j / T - 1|)).card : ℝ) * (ε*T)^2 ≤
      J.card * (μ + δ * μ^2) := by
  let bad := J.filter (fun j => 2*ε < |partnerCell P E j / T - 1|)
  have hpoint (j : β) (hj : j ∈ bad) : (ε*T)^2 ≤ (partnerCell A E j - μ)^2 := by
    have h := (mem_filter.mp hj).2
    rw [div_sub_one hT.ne', abs_div, abs_of_pos hT, lt_div_iff₀ hT] at h
    have ht : |partnerCell P E j - T| ≤ |partnerCell P E j - partnerCell A E j| +
        |partnerCell A E j - μ| + |μ - T| := by
      calc
        _ ≤ |partnerCell P E j - μ| + |μ - T| := abs_sub_le _ _ _
        _ ≤ _ := add_le_add_left (abs_sub_le _ _ _) _
    have hl : ε*T ≤ |partnerCell A E j - μ| := by
      linarith only [h,ht,partnerCell_exceptions P A E j hA,hclose]
    exact sq_le_sq.mpr (by rwa [abs_of_pos (mul_pos hε hT)])
  calc
    _ = ∑ _j ∈ bad, (ε*T)^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ bad, (partnerCell A E j - μ)^2 := sum_le_sum hpoint
    _ ≤ ∑ j ∈ J, (partnerCell A E j - μ)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ ≤ _ := partnerCell_variance_le A J E μ δ hδ hE hμ hpairs

end PrimeShifts
