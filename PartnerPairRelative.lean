module
public import PartnerPairMajorant
public import PartnerPoissonLimit
@[expose] public section

/-!
# A relative two-source estimate from one-draw counts

The four-cell estimate is compared to the exact binomial marginals.
The descending factorial keeps the loss for repeated indices separate.
-/

namespace PrimeShifts
open Finset

private theorem pattern_normalize (M R S A B C Y W Z T δ : ℝ) (k j : ℕ)
    (hj : j ≤ k) (hm : 0 ≤ M) (hr : 0 ≤ R) (hs : 0 ≤ S) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hy : 0 ≤ Y) (hw : 0 ≤ W) (hz : 0 ≤ Z)
    (hC : C * j.factorial ≤ (k.choose j:ℝ) * (R^j * Y^(k-j) * W^j))
    (hY : M*Y ≤ Z*A*B) (hW : M*W ≤ T*S)
    (hscale : Z^(k-j) * T^j ≤ (1+δ) * (k.descFactorial j:ℝ)) :
    M^k * C ≤ (1+δ) * ((k.choose j:ℝ) * (R^j * A^(k-j))) *
      ((k.choose j:ℝ) * (S^j * B^(k-j))) := by
  have hfac : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  apply le_of_mul_le_mul_right _ hfac
  have hprod : M^k = M^(k-j) * M^j := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hC (pow_nonneg hm _)).trans ?_
  calc
    _ = (k.choose j:ℝ) * R^j * ((M*Y)^(k-j) * (M*W)^j) := by
      rw [hprod, mul_pow, mul_pow]
      ring
    _ ≤ (k.choose j:ℝ) * R^j * ((Z*A*B)^(k-j) * (T*S)^j) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ (mul_nonneg hm hy) hY _)
          (pow_le_pow_left₀ (mul_nonneg hm hw) hW _) (by positivity) (by positivity))
        (by positivity)
    _ = (k.choose j:ℝ) * R^j * (A^(k-j) * B^(k-j) * S^j) * (Z^(k-j) * T^j) := by
      simp only [mul_pow]
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hscale (show
        0 ≤ (k.choose j:ℝ) * R^j * (A^(k-j) * B^(k-j) * S^j) by positivity)).trans ?_
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      exact le_of_eq (by ring)

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The constraints on Y,U,V and Z,T use only cardinalities of subsets
of a single draw. The final condition involves the sample size alone. -/
theorem partner_pattern_relative (A B : Finset α) (k j : ℕ) (hj : j ≤ k)
    (Y U V Z T δ : ℝ) (hu : 0 ≤ U) (hv : 0 ≤ V) (hz : 0 ≤ Z)
    (hy : (((univ \ A) \ B).card:ℝ) ≤ Y)
    (hxu : ((A ∩ B).card:ℝ) ≤ A.card * U) (hyv : (((univ \ A) ∩ B).card:ℝ) ≤ Y * V)
    (hY : (Fintype.card α:ℝ)*Y ≤ Z*(univ \ A).card*(univ \ B).card)
    (hW : (Fintype.card α:ℝ)*(j*U + ((k-j:ℕ):ℝ)*V) ≤ T*B.card)
    (hscale : Z^(k-j) * T^j ≤ (1+δ) * (k.descFactorial j:ℝ)) :
    (Fintype.card α:ℝ)^k * (patternCountEvent (fun _ : Fin k => univ) A j ∩
      patternCountEvent (fun _ => univ) B j).card ≤
      (1+δ) * (patternCountEvent (fun _ : Fin k => univ) A j).card *
        (patternCountEvent (fun _ : Fin k => univ) B j).card := by
  have hx : ((A \ B).card:ℝ) ≤ A.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
  have hp := partner_pair_four_cells A B k j A.card Y U V hu hv hx hy hxu hyv
  have hn := pattern_normalize (Fintype.card α) A.card B.card (univ \ A).card
    (univ \ B).card _ Y _ Z T δ k j hj (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) ((Nat.cast_nonneg _).trans hy) (by positivity)
    hz hp hY hW hscale
  rw [patternCountEvent_binomial, patternCountEvent_binomial, univ_inter, univ_inter]
  push_cast
  exact hn

end PrimeShifts
