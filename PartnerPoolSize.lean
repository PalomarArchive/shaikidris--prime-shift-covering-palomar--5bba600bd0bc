module
public import PartnerProgressionPool
public import PrimeShifts.PrimePairAsymptotic
@[expose] public section

/-!
# The progression contains exponentially many indices in log X

The estimate is uniform over all allowed moduli, including proper divisors.
-/

namespace PrimeShifts
open Real Filter Finset

theorem partner_modulus_small (a : ℝ) (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, 1 ≤ v → ∀ w, PartnerModulus X v w →
      (w:ℝ) ≤ exp (log X*a) := by
  filter_upwards [eventually_gt_atTop 1,(tendsto_log_atTop.comp tendsto_log_atTop).eventually
      (eventually_ge_atTop (max 1 (1/a)))] with X hx h v hv w hw
  obtain ⟨hw,n,hd,hn⟩ := hw
  have h1 : 1 ≤ log (log X) := (le_max_left _ _).trans h
  have h2 : 1/a ≤ log (log X) := (le_max_right _ _).trans h
  have h3 : log (log X) ≤ log (log X)^2 * (1+v) := by
    nlinarith [mul_nonneg (sq_nonneg (log (log X))) (show 0 ≤ v by linarith)]
  refine (Nat.cast_le.mpr (Nat.le_of_dvd (primorial_pos n) hd)).trans
    (hn.trans (exp_le_exp.mpr ?_))
  apply (div_le_iff₀ (zero_lt_one.trans_le (h1.trans h3))).mpr
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).mp (h2.trans h3)) (log_pos hx).le]

theorem partner_many_indices (β : ℝ) (hβ : 0 < β) :
    ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, 1 ≤ v → ∀ w, PartnerModulus X v w →
      exp (log X*(β/2)) ≤ (⌊X^β⌋₊/w:ℕ) := by
  have ht := tendsto_exp_atTop.comp
    (tendsto_log_atTop.atTop_mul_const (show 0 < β/4 by positivity))
  filter_upwards [eventually_gt_atTop 1, partner_modulus_small (β/4) (by positivity),
    ht.eventually (eventually_ge_atTop 2)] with X hx h ht' v hv w hw
  have hp : 0 < X := zero_lt_one.trans hx
  have hl := log_pos hx
  have h1 : 1 ≤ exp (log X*(β/2)) := one_le_exp (by positivity)
  have h2 : 2 ≤ exp (log X*(β/4)) := ht'
  apply (Nat.le_ceil _).trans
  apply Nat.cast_le.mpr
  apply (Nat.le_div_iff_mul_le hw.1).mpr
  apply Nat.le_floor
  rw [Nat.cast_mul]
  have hc := (Nat.ceil_lt_add_one (exp_pos (log X*(β/2))).le).le
  refine (mul_le_mul hc (h v hv w hw) (by positivity) (by positivity)).trans ?_
  have hm : exp (log X*(β/2)) + 1 ≤ exp (log X*(β/2)) * exp (log X*(β/4)) := by
    linarith only [h1,mul_le_mul_of_nonneg_left h2 (exp_pos (log X*(β/2))).le]
  refine (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,rpow_def_of_pos hp]
  exact le_of_eq (by congr 1; ring)

theorem partner_length_bounds (β : ℝ) (hβ : 0 < β) :
    ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, 1 ≤ v → ∀ w, PartnerModulus X v w →
      let M := ⌊X^β⌋₊ / w
      2 ≤ M ∧ log X * (β/2) ≤ log (M:ℝ) ∧
        18 * (Nat.sqrt M:ℝ) ≤ (M:ℝ) / (log (M:ℝ))^2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (nat_sqrt_error_eventually.and (eventually_ge_atTop 2))
  have ht := tendsto_exp_atTop.comp
    (tendsto_log_atTop.atTop_mul_const (show 0 < β/2 by positivity))
  filter_upwards [partner_many_indices β hβ,ht.eventually (eventually_ge_atTop (N:ℝ))]
    with X h ht' v hv w hw
  have hl := h v hv w hw
  obtain ⟨he,h2⟩ := hN _ (Nat.cast_le.mp (le_trans ht' hl))
  exact ⟨h2,by simpa only [log_exp] using log_le_log (exp_pos _) hl,he⟩

end PrimeShifts
