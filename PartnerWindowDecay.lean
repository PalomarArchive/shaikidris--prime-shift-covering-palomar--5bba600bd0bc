module
public import PartnerWindowSandwich
@[expose] public section

/-!
# Shrinking the cube-root range to absorb the rare-cell loss

For D = 1 + C log C the loss exp(D v) and four powers of log X
fit inside either branch of the Appendix B decay rate.
-/

namespace PrimeShifts
open Finset Real Filter Asymptotics

theorem partner_intensity_dominates (B : ℝ) (hB : 0 < B) :
    ∀ᶠ X : ℝ in atTop, B * log (log X) ≤ partnerIntensityMax X := by
  have ht := (isLittleO_log_rpow_rpow_atTop (4:ℝ) zero_lt_one).bound
    (show 0 < 1/B^3 by positivity)
  filter_upwards [tendsto_log_atTop.eventually ht,
    tendsto_log_atTop.eventually (eventually_gt_atTop 1)] with X h hl
  have ha := log_pos hl
  have hl' := zero_lt_one.trans hl
  have he : partnerIntensityMax X ^ 3 = log X / log (log X) := by
    unfold partnerIntensityMax
    rw [← rpow_mul_natCast (div_nonneg hl'.le ha.le)]
    norm_num
  have hp : 0 < partnerIntensityMax X := by unfold partnerIntensityMax; positivity
  apply (pow_le_pow_iff_left₀ (by positivity) hp.le (by decide : (3:ℕ) ≠ 0)).mp
  rw [he,le_div_iff₀ ha]
  norm_num [Real.norm_eq_abs,abs_of_pos hl',abs_of_pos ha] at h
  field_simp at h
  linarith only [h]

noncomputable def partnerDecayScale (X v : ℝ) :=
  min ((log (log X))^2 * (1+v)) (partnerIntensityMax X)

theorem partner_window_decay (a D : ℝ) (ha : 0 < a) (hd : 0 < D) :
    ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, 1 ≤ v → v ≤ a/(2*D) * partnerIntensityMax X →
      (log X)^4 * exp (-(a * partnerDecayScale X v)) ≤ exp (-(D*v)) := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_log_atTop).eventually
    (eventually_ge_atTop (max 1 (max (4/a) (D/a)))),
    partner_intensity_dominates (8/a) (by positivity),
    eventually_gt_atTop 1] with X hh hu hx v hv hv'
  let A := log (log X)
  have h₁ : 4/a ≤ A := (le_max_left _ _).trans ((le_max_right _ _).trans hh)
  have h₂ : D/a ≤ A := (le_max_right _ _).trans ((le_max_right _ _).trans hh)
  have hp : 1 ≤ A := (le_max_left _ _).trans hh
  have hv₀ := zero_lt_one.trans_le hv
  have hlow : 4*A+D*v ≤ a*(A^2*(1+v)) := by
    have hl := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp h₁) (zero_le_one.trans hp)
    have hr := (div_le_iff₀ ha).mp h₂
    have hh' := mul_le_mul_of_nonneg_left hp (show 0 ≤ A*a by positivity)
    rw [mul_one] at hh'
    linarith only [hl,mul_le_mul_of_nonneg_right (hr.trans hh') hv₀.le]
  have hhigh : 4*A+D*v ≤ a*partnerIntensityMax X := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ha] at hu
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 2*D)] at hv'
    change 8*A ≤ _ at hu
    linarith only [hu,hv']
  have hb : 4*A+D*v ≤ a*partnerDecayScale X v := by
    unfold partnerDecayScale
    rw [mul_min_of_nonneg _ _ ha.le]
    exact le_min hlow hhigh
  have he : (log X)^4 = exp (4*A) := by
    simpa only [A,Nat.cast_ofNat,exp_log (log_pos hx)] using (exp_nat_mul (log (log X)) 4).symm
  rw [he,← exp_add,exp_le_exp]
  linarith only [hb]

end PrimeShifts
