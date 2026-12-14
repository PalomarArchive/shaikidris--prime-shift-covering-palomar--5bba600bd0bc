module
public import PartnerWindow
@[expose] public section

/-!
# From the weighted window to one-draw frequencies

Only the elementary logarithm bounds on primes of the clipped block
enter here. The relative precision is measured at the actual modulus.
-/

namespace PrimeShifts
open Finset Real

private theorem partner_rate_transfer (r b W L : ℝ)
    (hb : 0 < b) (hl : 1 ≤ L) (hlo : r ≤ b*W) (hhi : b*W*L ≤ r*(L+1))
    (hw : |W-1| ≤ 1/L) : |r-b| ≤ 2*b/L := by
  obtain ⟨h1,h2⟩ := abs_le.mp hw
  have hl₀ : 0 < L := by linarith
  rw [← neg_div] at h1
  have h3 := (div_le_iff₀ hl₀).mp h1
  have h4 := (le_div_iff₀ hl₀).mp h2
  have he : (b-r)*(L+1) ≤ 2*b := by
    linarith only [mul_le_mul_of_nonneg_left h3 hb.le,hhi]
  rw [abs_le,← neg_div]
  constructor
  · apply (div_le_iff₀ hl₀).mpr
    by_cases h : b ≤ r
    · linarith only [hb,mul_le_mul_of_nonneg_right h hl₀.le]
    linarith only [he,h]
  apply (le_div_iff₀ hl₀).mpr
  linarith only [hb,mul_le_mul_of_nonneg_left h4 hb.le,mul_le_mul_of_nonneg_right hlo hl₀.le]

theorem partner_window_rate (X β L : ℝ) (w p i : ℕ) (hi : i < w)
    (hl : 1 ≤ L) (hM : 0 < ⌊X^β⌋₊/w)
    (P : Finset ℕ) (hP : ∀ n ∈ P, L ≤ log n ∧ log n ≤ L+1)
    (hW : |partnerWindowWeight P w (⌊X^β⌋₊/w) (p%w) (p+i) - 1| ≤ 1/L) :
    |partnerRate P (partnerProgressionPool X β w) p - partnerBaseRate L w| ≤
      2 * partnerBaseRate L w / L := by
  let M := ⌊X^β⌋₊/w
  let A := partnerWindow P w M (p%w) (p+i)
  have hw : 0 < w := by omega
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  have ht : 0 < (w.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hw
  have hl₀ := zero_lt_one.trans_le hl
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hlower : (A.card:ℝ)*L ≤ ∑ n ∈ A, log n := by
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s := A) (f := fun _ => L) (g := fun n : ℕ => log n)
        fun n hn => (hP n (mem_filter.mp hn).1).1)
  have hupper : ∑ n ∈ A, log n ≤ (A.card:ℝ)*(L+1) := by
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s := A) (f := fun n : ℕ => log n) (g := fun _ => L+1)
        fun n hn => (hP n (mem_filter.mp hn).1).2)
  rw [partnerRate,partnerProgressionPool_card X β w hw,← partner_window_card P X β w p i hi]
  refine partner_rate_transfer _ _ _ _ (by unfold partnerBaseRate; positivity) hl ?_ ?_ hW
  · change (A.card:ℝ) / M ≤ _ * partnerWindowWeight P w M _ _
    rw [partnerBaseRate,partnerWindowWeight,Nat.cast_mul]
    field_simp
    exact hlower
  change _ * partnerWindowWeight P w M _ _ * L ≤ (A.card:ℝ) / M * (L+1)
  rw [partnerBaseRate,partnerWindowWeight,Nat.cast_mul]
  field_simp
  exact hupper

theorem partner_block_log (X : ℝ) (hx : 1 ≤ X) (n : ℕ) (hn : n ∈ partnerBlock X) :
    log X ≤ log n ∧ log n ≤ log X+1 := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  have hp := zero_lt_one.trans_le hx
  have hl' : X < (n:ℝ) := (Nat.floor_lt hp.le).mp hl
  have hu' : (n:ℝ) ≤ X + X^(3/4:ℝ) :=
    (Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))
  refine ⟨log_le_log hp hl'.le,?_⟩
  have hu₂ : (n:ℝ) ≤ X * 2 := by
    linarith only [hu',rpow_le_self_of_one_le hx (by norm_num : (3/4:ℝ) ≤ 1)]
  refine (log_le_log (hp.trans hl') hu₂).trans ?_
  rw [log_mul hp.ne' (by norm_num : (2:ℝ) ≠ 0)]
  linarith only [Real.log_two_lt_d9]

end PrimeShifts
