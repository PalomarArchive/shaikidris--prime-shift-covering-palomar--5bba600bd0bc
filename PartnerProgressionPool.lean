module
public import PartnerPrimorialRate
public import PrimeShifts.Definitions
@[expose] public section

/-!
# Exact progression pool and its capacity

H is rounded before dividing by the modulus. A subset of the pool
consists of distinct positive shifts, including Mw as the last choice.
-/

namespace PrimeShifts
open Real Filter Finset
open scoped Topology

noncomputable def partnerProgressionPool (X β : ℝ) (w : ℕ) : Finset ℕ :=
  (Icc 1 (⌊X ^ β⌋₊ / w)).image (fun i => i*w)

theorem partnerProgressionPool_card (X β : ℝ) (w : ℕ) (hw : 0 < w) :
    (partnerProgressionPool X β w).card = ⌊X ^ β⌋₊ / w := by
  rw [partnerProgressionPool, card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hw h),
    Nat.card_Icc]
  simp

private theorem partner_pool_power (β : ℝ) (hβ : 0 < β) :
    ∀ᶠ L : ℝ in atTop, 4*L^4+1 ≤ exp (L*(β/2)) := by
  have hl : Tendsto (fun L : ℝ => log L/L) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop 5,
    hl.eventually (gt_mem_nhds (show 0 < β/10 by positivity))] with L hL h
  have h0 : 0 < L := by linarith
  have h' := (div_lt_iff₀ h0).mp h
  calc
    _ ≤ 5*L^4 := by linarith [one_le_pow₀ (show 1 ≤ L by linarith) (n := 4)]
    _ ≤ L^5 := by
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right hL.le (by positivity : 0 ≤ L^4)).trans_eq (mul_comm _ _)
    _ = exp (log (L^5)) := (exp_log (by positivity)).symm
    _ ≤ _ := by rw [exp_le_exp, log_pow]; push_cast; linarith

theorem partner_pool_capacity (β : ℝ) (hβ : 0 < β) :
    ∀ᶠ X : ℝ in atTop, ∀ w : ℕ, 0 < w → (w:ℝ) ≤ exp (log X*(β/2)) →
      4*(log X)^4 ≤ (partnerProgressionPool X β w).card := by
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually
    (partner_pool_power β hβ)] with X hx h w hw hw'
  rw [partnerProgressionPool_card X β w hw]
  apply (Nat.le_ceil _).trans
  apply Nat.cast_le.mpr
  apply (Nat.le_div_iff_mul_le hw).mpr
  apply Nat.le_floor
  rw [Nat.cast_mul]
  have h' : (⌈4*(log X)^4⌉₊:ℝ) ≤ exp (log X*(β/2)) :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*(log X)^4)).le.trans h
  refine (mul_le_mul h' hw' (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add,rpow_def_of_pos hx]
  exact le_of_eq (by congr 1; ring)

/-- The upper bound on the primorial is the one in Theorem 4. -/
def PartnerModulus (X v : ℝ) (w : ℕ) : Prop :=
  0 < w ∧ ∃ n : ℕ, w ∣ primorial n ∧
    (primorial n:ℝ) ≤ exp (log X / ((log (log X))^2 * (1+v)))

theorem partner_modulus_bounds (β : ℝ) (hβ : 0 < β) :
    ∃ Γ : ℝ, ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, 1 ≤ v → ∀ w, PartnerModulus X v w →
      1 ≤ partnerBaseRate (log X) w * log X ∧
      partnerBaseRate (log X) w * log X ≤ Γ * log (log X) ∧
      4*(log X)^4 ≤ (partnerProgressionPool X β w).card := by
  obtain ⟨Γ,hg⟩ := partner_primorial_rates
  refine ⟨Γ,?_⟩
  filter_upwards [tendsto_log_atTop.eventually hg,partner_pool_capacity β hβ,
    tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually
      (eventually_ge_atTop (max 1 (2/β)))] with X hm hp hl ha v hv w hw
  obtain ⟨hw,n,hd,hn⟩ := hw
  have h1 : 1 ≤ log (log X) := (le_max_left _ _).trans ha
  have h2 : 2/β ≤ log (log X) := (le_max_right _ _).trans ha
  have h3 : log (log X) ≤ log (log X)^2 * (1+v) := by
    nlinarith [mul_nonneg (sq_nonneg (log (log X))) (show 0 ≤ v by linarith)]
  have h4 := h1.trans h3
  have h5 := h2.trans h3
  have hd0 := zero_lt_one.trans_le h4
  have hupper := hn.trans (exp_le_exp.mpr (div_le_self hl.le h4))
  obtain ⟨hlo,hhi⟩ := hm n w hupper hw hd
  refine ⟨hlo,hhi,hp w hw ?_⟩
  refine (Nat.cast_le.mpr (Nat.le_of_dvd (primorial_pos n) hd)).trans (hn.trans (exp_le_exp.mpr ?_))
  apply (div_le_iff₀ hd0).mpr
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hβ).mp h5) hl.le]

end PrimeShifts
