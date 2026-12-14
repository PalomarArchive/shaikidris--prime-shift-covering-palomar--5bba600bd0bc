module
public import PartnerDrawPatterns
@[expose] public section

/-!
# Upper bound for two equal hit counts in a common ordered sample

For each fixed first pattern, bound the second hits with weights U,V
inside and outside that pattern. Expanding the j-th power counts all
distinct assignments with multiplicity j! and admits repetitions as
an upper bound. No estimate from below on simultaneous hits is needed.
-/

namespace PrimeShifts
open Finset
variable {α : Type*} [DecidableEq α] {k : ℕ}

theorem patternCountEvent_majorant (A : Fin k → Finset α) (B : Finset α)
    (j : ℕ) (D w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, ((A i \ B).card:ℝ) ≤ D i)
    (hh : ∀ i, ((A i ∩ B).card:ℝ) ≤ D i * w i) :
    ((patternCountEvent A B j).card:ℝ) * j.factorial ≤
      (∏ i, D i) * (∑ i, w i)^j := by
  have hD : 0 ≤ ∏ i, D i := prod_nonneg fun i _ => (Nat.cast_nonneg _).trans (hm i)
  rw [patternCountEvent_sum, Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (partner_weighted_patterns j w hw) hD)
  rw [← mul_assoc, mul_sum]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro I _
  rw [Nat.cast_prod]
  have ht : (∏ i ∈ I, w i) = ∏ i, if i ∈ I then w i else 1 := by
    rw [prod_ite_mem, univ_inter]
  rw [ht, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) ?_
  intro i _
  by_cases h : i ∈ I
  · simpa [patternCell, h] using hh i
  · simpa [patternCell, h] using hm i

private theorem pattern_product (I : Finset (Fin k)) (x y : ℝ) :
    (∏ i, if i ∈ I then x else y) = x^I.card * y^(k-I.card) := by
  have h1 : (univ.filter fun i => i ∈ I) = I := by ext; simp
  have h2 := card_filter_add_card_filter_not (s := univ) (fun i => i ∈ I)
  rw [h1, card_univ, Fintype.card_fin] at h2
  have h3 : (univ.filter fun i => i ∉ I).card = k-I.card := by omega
  rw [prod_ite, prod_const, prod_const, h1, h3]

private theorem pattern_sum (I : Finset (Fin k)) (u v : ℝ) :
    (∑ i, if i ∈ I then u else v) = I.card*u + ((k-I.card:ℕ):ℝ)*v := by
  have h1 : (univ.filter fun i => i ∈ I) = I := by ext; simp
  have h2 := card_filter_add_card_filter_not (s := univ) (fun i => i ∈ I)
  rw [h1, card_univ, Fintype.card_fin] at h2
  have h3 : (univ.filter fun i => i ∉ I).card = k-I.card := by omega
  rw [sum_ite, sum_const, sum_const, h1, h3, nsmul_eq_mul, nsmul_eq_mul]

/-- A bound in terms of the four single-draw cells. X,Y bound misses
in the second coordinate. XU,YV bound hits in that coordinate. -/
theorem partner_pair_four_cells [Fintype α] (A B : Finset α) (k j : ℕ)
    (X Y U V : ℝ) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hx : ((A \ B).card:ℝ) ≤ X) (hy : (((univ \ A) \ B).card:ℝ) ≤ Y)
    (hxu : ((A ∩ B).card:ℝ) ≤ X * U) (hyv : (((univ \ A) ∩ B).card:ℝ) ≤ Y * V) :
    ((patternCountEvent (fun _ : Fin k => univ) A j ∩
      patternCountEvent (fun _ => univ) B j).card:ℝ) * j.factorial ≤
      (k.choose j:ℝ) * (X^j * Y^(k-j) * (j*U + ((k-j:ℕ):ℝ)*V)^j) := by
  rw [patternPair_sum, Nat.cast_sum, sum_mul]
  have hn : ((univ : Finset (Fin k)).powersetCard j).card = k.choose j := by simp
  rw [← hn, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro I hI
  let D (i : Fin k) := if i ∈ I then X else Y
  let w (i : Fin k) := if i ∈ I then U else V
  have hw (i) : 0 ≤ w i := by unfold w; split <;> assumption
  have hm (i) : ((patternCell (fun _ => univ) A I i \ B).card:ℝ) ≤ D i := by
    by_cases h : i ∈ I
    · simpa [patternCell, D, h] using hx
    · simpa [patternCell, D, h] using hy
  have hh (i) : ((patternCell (fun _ => univ) A I i ∩ B).card:ℝ) ≤ D i * w i := by
    by_cases h : i ∈ I
    · simpa [patternCell, D, w, h] using hxu
    · simpa [patternCell, D, w, h] using hyv
  refine (patternCountEvent_majorant _ B j D w hw hm hh).trans ?_
  unfold D w
  rw [pattern_product, pattern_sum, (mem_powersetCard.mp hI).2]

end PrimeShifts
