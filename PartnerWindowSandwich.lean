module
public import PartnerWindowLimit
@[expose] public section

/-!
# A mean-square bound that ignores small errors

Offsets up to 1/(2L) in the two smoothing means need no exceptional
budget. The one-sided errors may be different on each grid cell.
-/

namespace PrimeShifts
open Finset Real Filter

noncomputable def partnerTrimmedSquare (L W : ℝ) :=
  (max 0 (|W-1| - 1/(2*L)))^2

theorem partner_window_sandwich {L W a b : ℝ}
    (ha : 1-1/(2*L)-|a| ≤ W) (hb : W ≤ 1+1/(2*L)+|b|) :
    partnerTrimmedSquare L W ≤ a^2+b^2 := by
  have h : |W-1| - 1/(2*L) ≤ max |a| |b| := by
    rw [sub_le_iff_le_add,abs_le]
    constructor
    · linarith only [ha,le_max_left |a| |b|]
    linarith only [hb,le_max_right |a| |b|]
  have hm := max_le (le_max_of_le_left (abs_nonneg a)) h
  refine (pow_le_pow_left₀ (le_max_left _ _) hm 2).trans ?_
  rcases le_total |a| |b| with h|h
  · rw [max_eq_right h,sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_left h,sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem partner_window_miss_le (L W : ℝ) (hl : 0 < L) :
    partnerWindowMiss L W ≤ 4*L^2 * partnerTrimmedSquare L W := by
  unfold partnerWindowMiss partnerTrimmedSquare
  split
  · positivity
  rename_i h
  have h₁ : 1/(2*L) ≤ max 0 (|W-1|-1/(2*L)) := by
    have he : 1/(2*L)+1/(2*L) = 1/L := by ring
    exact le_max_of_le_right (by linarith only [he,h])
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4*L^2))
  exact le_of_eq (by field_simp; ring)

noncomputable def partnerTrimmedEnergy (X β : ℝ) (w : ℕ) :=
  ∑ t ∈ partnerWindowGrid ⌊X⌋₊ ⌊X+X^(3/4:ℝ)⌋₊ w,
    partnerTrimmedSquare (log X)
      (partnerWindowWeight (partnerBlock X) w (⌊X^β⌋₊/w) t.1 t.2)

theorem partner_window_misses_le (X β : ℝ) (w : ℕ) (hl : 0 < log X) :
    partnerBlockMisses X β w ≤ 4*(log X)^2 * partnerTrimmedEnergy X β w := by
  unfold partnerBlockMisses partnerWindowMisses partnerTrimmedEnergy
  rw [mul_sum]
  exact sum_le_sum fun _ _ => partner_window_miss_le _ _ hl

end PrimeShifts
