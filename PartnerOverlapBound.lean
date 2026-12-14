module
public import PartnerOverlap
public import PartnerChosenModulus
@[expose] public section

/-!
# The deterministic two-source estimate (B.5b)

The first inequality holds for all positive divisors. For the second
we use maximality of the primorial before removal of at most one prime.
The constants are independent of the sources, the intensity and X.
-/

namespace PrimeShifts
open Real Filter Finset

theorem partner_overlap_log_bound (β : ℝ) (hb : 0 < β) (hb' : β ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, 1 ≤ v → ∀ w, PartnerModulus X v w →
      let s := partnerProgressionPool X β w
      let P := partnerBlock X
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
        ((partnerHits P s p ∩ partnerHits P s q).card:ℝ) ≤
          K * (log (log X)/log X)^2 * s.card := by
  obtain ⟨K,hK,h⟩ := partner_overlap_mixed β hb hb'
  obtain ⟨Γ,hΓ⟩ := partner_modulus_bounds β hb
  refine ⟨K*(|Γ|+1),by positivity,?_⟩
  filter_upwards [h,hΓ,tendsto_log_atTop.eventually (eventually_gt_atTop 1)]
    with X h hΓ hx v hv w hw
  have hl := zero_lt_one.trans hx
  have ha := log_pos hx
  have hrate : partnerBaseRate (log X) w ≤ (|Γ|+1)*(log (log X)/log X) := by
    rw [← mul_div_assoc,le_div_iff₀ hl]
    exact (hΓ v hv w hw).2.1.trans (mul_le_mul_of_nonneg_right
      (by linarith only [le_abs_self Γ]) ha.le)
  dsimp only
  intro p hp q hq hne
  refine (h v hv w hw p hp q hq hne).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrate hK.le)
    (div_nonneg ha.le hl.le)).trans_eq (by ring)

theorem partner_overlap_bound (β c : ℝ) (hb : 0 < β) (hb' : β ≤ 1) (hc : 0 < c) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, 1 ≤ v → v ≤ c*partnerIntensityMax X →
      ∀ w, PartnerChosenModulus X v w →
      let s := partnerProgressionPool X β w
      let P := partnerBlock X
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
        ((partnerHits P s p ∩ partnerHits P s q).card:ℝ) ≤
          E * (partnerBaseRate (log X) w)^2 * s.card := by
  obtain ⟨K,hK,h⟩ := partner_overlap_mixed β hb hb'
  obtain ⟨D,hD,hd⟩ := partner_chosen_rate_lower c hc
  refine ⟨K*D,by positivity,?_⟩
  filter_upwards [h,hd,eventually_gt_atTop 1] with X h hd hx v hv hv' w hw
  have hr : 0 ≤ partnerBaseRate (log X) w := by
    have := log_pos hx
    unfold partnerBaseRate
    positivity
  dsimp only
  intro p hp q hq hne
  refine (h v hv w hw.admissible p hp q hq hne).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (hd v hv hv' w hw) (mul_nonneg hK.le hr)).trans_eq (by ring)

end PrimeShifts
