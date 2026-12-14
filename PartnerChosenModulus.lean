module
public import PartnerPrescribedBlock
@[expose] public section

/-!
# The largest primorial and deletion of one prime

The estimate allows any one prime to be removed. Choosing which prime
to remove in the zero-free region argument is a separate matter.
-/

namespace PrimeShifts
open Real Filter Finset Asymptotics

def PartnerChosenModulus (X v : ℝ) (w : ℕ) : Prop :=
  let T := exp (log X / ((log (log X))^2 * (1+v)))
  ∃ n : ℕ, (primorial n:ℝ) ≤ T ∧ (∀ a : ℕ, (primorial a:ℝ) ≤ T → primorial a ≤ primorial n) ∧
    (primorial n = w ∨ ∃ r : ℕ, r.Prime ∧ primorial n = r*w)

theorem PartnerChosenModulus.admissible {X v : ℝ} {w : ℕ}
    (h : PartnerChosenModulus X v w) : PartnerModulus X v w := by
  obtain ⟨n,hn,_,he⟩ := h
  have hd : w ∣ primorial n := by
    rcases he with he | ⟨r,_,he⟩
    · exact he.symm.dvd
    · exact he.symm ▸ dvd_mul_left _ _
  exact ⟨Nat.pos_of_dvd_of_pos hd (primorial_pos _),n,hd,hn⟩

private theorem partner_ratio_delete (w n : ℕ)
    (h : primorial n = w ∨ ∃ r : ℕ, r.Prime ∧ primorial n = r*w) :
    (w.totient:ℝ)/w ≤ 2 * (((primorial n).totient:ℝ)/primorial n) := by
  rcases h with h | ⟨r,hr,he⟩
  · rw [h]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have sq := squarefree_primorial n
  rw [he] at sq ⊢
  have hw : 0 < w := Nat.pos_of_dvd_of_pos (dvd_mul_left w r) (he ▸ primorial_pos n)
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have hu : (r:ℝ) ≤ 2*r.totient := by
    exact_mod_cast (show r ≤ 2*r.totient by rw [Nat.totient_prime hr]; have := hr.two_le; omega)
  rw [Nat.totient_mul (Nat.coprime_of_squarefree_mul sq), Nat.cast_mul,Nat.cast_mul]
  field_simp
  exact hu

private theorem partner_ratio_mono (a n : ℕ) (h : primorial a ≤ primorial n) :
    ((primorial n).totient:ℝ)/primorial n ≤ ((primorial a).totient:ℝ)/primorial a := by
  rcases le_total a n with ha | ha
  · rw [primorial_totient_div,primorial_totient_div]
    apply prod_le_prod_of_subset_of_le_one₀
    · exact fun _ hp => Nat.mem_primesLE.mpr
        ⟨(Nat.mem_primesLE.mp hp).1.trans ha,(Nat.mem_primesLE.mp hp).2⟩
    · intro p hp
      have h' : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
      exact sub_nonneg.mpr (div_le_self (by norm_num) h')
    · exact fun _ _ _ => sub_le_self _ (by positivity)
  rw [le_antisymm h (primorial_mono ha)]

theorem partner_cutoff_lower (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, 1 ≤ v → v ≤ c * partnerIntensityMax X →
      (log X)^(1/3:ℝ) ≤ log X / ((log (log X))^2 * (1+v)) := by
  have hn := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ) < 1/3)).bound
    (show 0 < 1/(2*c) by positivity)
  filter_upwards [tendsto_log_atTop.eventually hn,eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 1)]
    with X h hx ha v hv hv'
  have hl := log_pos hx
  have ha' : 1 ≤ log (log X) := ha
  have ha₀ : 0 < log (log X) := zero_lt_one.trans_le ha'
  let t := (log X)^(1/3:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have ht₃ : t^3 = log X := by
    unfold t
    rw [← rpow_mul_natCast hl.le]
    norm_num
  have hu : partnerIntensityMax X ≤ t :=
    rpow_le_rpow (by positivity) (div_le_self hl.le ha') (by norm_num)
  have hv₂ : 1+v ≤ 2*c*t := by
    linarith only [hv,hv',mul_le_mul_of_nonneg_left hu hc.le]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.rpow_two,abs_of_nonneg (by positivity),
    abs_of_nonneg ht.le] at h
  apply (le_div_iff₀ (by positivity)).mpr
  exact (mul_le_mul_of_nonneg_left (mul_le_mul h hv₂ (by linarith) (by positivity))
    ht.le).trans_eq (by field_simp; exact ht₃)

/-- The lower bound on the base rate is uniform over each fixed cube-root range. -/
theorem partner_chosen_rate_lower (c : ℝ) (hc : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, 1 ≤ v → v ≤ c * partnerIntensityMax X →
      ∀ w : ℕ, PartnerChosenModulus X v w →
        log (log X)/log X ≤ D * partnerBaseRate (log X) w := by
  obtain ⟨K,hK,hK'⟩ := primorial_cutoff_totient_ratio_upper
  have ht := tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_log_atTop)
  refine ⟨6*K,by positivity,?_⟩
  filter_upwards [ht.eventually hK',partner_cutoff_lower c hc,
    tendsto_log_atTop.eventually (eventually_gt_atTop 1)] with X hk hcut hx v hv hv' w hw
  have hl := zero_lt_one.trans hx
  have ha := log_pos hx
  have hw' := hw.admissible.1
  obtain ⟨n,_,hmax,hd⟩ := hw
  let u := exp ((log X)^(1/3:ℝ))
  let a := ⌊log u / (4 * log 4)⌋₊
  have hu : 1 ≤ u := one_le_exp (by positivity)
  have hp : 1 ≤ (primorial a:ℝ) := by exact_mod_cast primorial_pos a
  have hpu : (primorial a:ℝ) ≤ u :=
    (show (primorial a:ℝ) ≤ (primorial a:ℝ)^2 by nlinarith).trans
      (primorial_log_cutoff_sq_le u hu)
  have hn := hmax a (hpu.trans (exp_le_exp.mpr (hcut v hv hv')))
  change ((primorial a).totient:ℝ)/primorial a ≤ K / log (log u) at hk
  rw [show log u = _ from log_exp _,log_rpow hl] at hk
  have ht' := (partner_ratio_delete w n hd).trans
    (mul_le_mul_of_nonneg_left ((partner_ratio_mono a n hn).trans hk) (by norm_num))
  have hw₀ : 0 < (w:ℝ) := by exact_mod_cast hw'
  have ht₀ : 0 < (w.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hw'
  rw [partnerBaseRate,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hl.le
  field_simp at ht' ⊢
  linarith only [ht']

end PrimeShifts
