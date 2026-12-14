module
public import PartnerPairRelative
@[expose] public section

/-!
# From single-draw overlaps to relative partner frequencies

Only an upper bound on the overlap is used. The conclusion compares
ordered samples with their exact marginals, even for the zero cell.
-/

namespace PrimeShifts
open Finset

private theorem pattern_miss_cost (M a b t Y u D : ℝ)
    (hm : 0 < M) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hd : 0 ≤ D)
    (ha' : a ≤ u*M) (hb' : b ≤ u*M)
    (ht : 0 ≤ t) (ht' : M*t ≤ D*a*b) (hy : Y = M-a-b+t) :
    M*Y ≤ (1+2*D*u^2)*(M-a)*(M-b) ∧ M ≤ Y*(1+4*u) := by
  have hz : M*(1-2*u) ≤ M-a-b := by linarith
  have hhalf : M/2 ≤ M-a-b := by
    linarith [mul_le_mul_of_nonneg_right hu' hm.le]
  have hprod : M^2 ≤ 2*(M-a)*(M-b) := by
    nlinarith only [mul_le_mul_of_nonneg_left hhalf hm.le, mul_nonneg ha hb]
  have hab := mul_le_mul ha' hb' hb (mul_nonneg hu hm.le)
  constructor
  · have h := mul_le_mul_of_nonneg_left hab hd
    have h' := mul_le_mul_of_nonneg_left hprod (show 0 ≤ D*u^2 by positivity)
    rw [hy]
    linarith only [h,h',ht',mul_nonneg ha hb]
  · have h := mul_le_mul_of_nonneg_right (show M/2 ≤ Y by linarith) hu
    linarith only [h,hy,ht,hz]

variable {α : Type*} [DecidableEq α] [Fintype α]

theorem partner_single_draw_pair (A B : Finset α) (k j : ℕ) (hj : j ≤ k)
    (u D δ : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hd : 0 ≤ D)
    (hm : 0 < (Fintype.card α:ℝ))
    (ha : (A.card:ℝ) ≤ u * Fintype.card α)
    (hb : (B.card:ℝ) ≤ u * Fintype.card α)
    (ht : (Fintype.card α:ℝ) * (A ∩ B).card ≤ D * A.card * B.card)
    (hscale : (1+2*D*u^2)^(k-j) * (k*(1+4*u)+j*D)^j ≤
      (1+δ) * (k.descFactorial j:ℝ)) :
    (Fintype.card α:ℝ)^k * (patternCountEvent (fun _ : Fin k => univ) A j ∩
      patternCountEvent (fun _ => univ) B j).card ≤
      (1+δ) * (patternCountEvent (fun _ : Fin k => univ) A j).card *
        (patternCountEvent (fun _ : Fin k => univ) B j).card := by
  let M : ℝ := Fintype.card α
  let Y : ℝ := ((univ \ A) \ B).card
  have hc (s : Finset α) : ((univ \ s).card:ℝ) = M - s.card := by
    have h := card_sdiff_add_card_eq_card (subset_univ s)
    rw [card_univ] at h
    exact eq_sub_of_add_eq (by unfold M; exact_mod_cast h)
  have hy : Y = M - A.card - B.card + (A ∩ B).card := by
    have hs : (univ \ A) \ B = univ \ (A ∪ B) := by ext; simp
    have hh : ((A ∪ B).card:ℝ) + (A ∩ B).card = A.card + (B.card:ℝ) := by
      exact_mod_cast card_union_add_card_inter A B
    unfold Y
    rw [hs, hc]
    linarith
  have h := pattern_miss_cost M A.card B.card (A ∩ B).card Y u D hm
    (by positivity) (by positivity) hu hu' hd ha hb (by positivity) ht hy
  refine partner_pattern_relative A B k j hj Y (D*B.card/M) ((1+4*u)*B.card/M)
    (1+2*D*u^2) (k*(1+4*u)+j*D) δ (by unfold M; positivity)
      (by unfold M; positivity) (by positivity) le_rfl ?_ ?_ ?_ ?_ hscale
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ hm).mpr
    linarith only [ht]
  · refine (show (((univ \ A) ∩ B).card:ℝ) ≤ B.card from
        Nat.cast_le.mpr (card_le_card inter_subset_right)).trans ?_
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hm).mpr
    linarith only [mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg (α := ℝ) B.card)]
  · rw [hc, hc]
    exact h.1
  · change M * _ ≤ _
    have hm' : 0 < M := hm
    rw [Nat.cast_sub hj]
    field_simp
    linarith only [show 0 ≤ (j:ℝ)*(1+4*u)*B.card by positivity]

end PrimeShifts
