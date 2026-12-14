module
public import PartnerIntensityScale
@[expose] public section

/-!
# The relative law throughout a cube-root range

All input sets, the modulus-dependent comparison rate and the intensity
can vary simultaneously. The upper range is cubed to avoid fractional
powers. This theorem uses only deterministic source estimates.
-/

namespace PrimeShifts
open Real Filter Finset
open scoped Topology

theorem partner_ceiling_collision (L v b : ℝ) (M : ℕ) (hL : 0 < L)
    (hv : 1 ≤ v) (hvL : v ≤ L) (hb : 0 < b) (hb1 : b ≤ 1)
    (hl : 1 ≤ b * L) (hM : 4*L^4 ≤ M) :
    ⌈v/b⌉₊^2 ≤ M := by
  have hk := (partner_ceil_size b v hb hb1 hv).2.2
  have hc : (⌈v/b⌉₊:ℝ) ≤ 2 * L^2 := by
    linarith only [mul_le_mul_of_nonneg_right hk hL.le,
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) ⌈v/b⌉₊),
      mul_le_mul_of_nonneg_right hvL hL.le]
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
  have hr : (⌈v/b⌉₊:ℝ)^2 ≤ M := by linarith only [hs,hM]
  exact_mod_cast hr

/-- The assumptions include no laws or moments of random lists. -/
theorem partner_cube_root_limit {ι : Type*} {l : Filter ι}
    (P A s : ι → Finset ℕ) (L b v τ : ι → ℝ) (C R E Λ Γ : ℝ)
    (hC : 1 ≤ C) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hL : Tendsto L l atTop) (hτ : Tendsto τ l (𝓝 0))
    (h : ∀ᶠ x in l, 1 ≤ v x ∧ 1 ≤ b x*L x ∧ b x*L x ≤ Γ*log (L x) ∧
      v x^3 * log (L x) ≤ Λ*L x ∧ exp (L x/2) ≤ (P x).card ∧ 4*L x^4 ≤ (s x).card ∧
      0 ≤ τ x ∧ PartnerSourceEstimates (P x) (A x) (s x) C (v x) (b x) (τ x) R E) :
    ∀ z : ℝ, 0 < z →
      Tendsto (fun x => partnerFailure (P x) (s x) ⌈v x/b x⌉₊ C (v x) z) l (𝓝 0) := by
  obtain ⟨hb,hvb,hvL⟩ := partner_intensity_limits L b v Λ Γ hL
    (h.mono fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩)
  have hrare := partner_rare_limit P L v C hC hL hvL
    (h.mono fun _ hx => ⟨hx.1,hx.2.2.2.2.1⟩)
  have hsize : ∀ᶠ x in l, 1 ≤ v x ∧ 0 < b x ∧ b x ≤ 1/8 := by
    filter_upwards [h, hL.eventually (eventually_gt_atTop 0),
      hb.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))] with x hx hl hd
    exact ⟨hx.1,pos_of_mul_pos_left (zero_lt_one.trans_le hx.2.1) hl.le,hd.le⟩
  obtain ⟨hmean,hcov⟩ := partner_cost_limits C R E v b τ hC hR hE
    (hsize.mono fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.trans (by norm_num)⟩) hvb hτ
  refine partnerFailure_tendsto_of_single_draw P A s (fun x => ⌈v x/b x⌉₊) C (4*E)
    v (fun x => 2*b x) (fun x => (2*R+1)*b x) τ hC ?_ hmean hcov hrare
  have hc := hb.const_mul C
  have hr := hb.const_mul R
  rw [mul_zero] at hc hr
  filter_upwards [h,hsize,hL.eventually (eventually_gt_atTop 0),
    hvL.eventually (gt_mem_nhds zero_lt_one),hc.eventually (gt_mem_nhds zero_lt_one),
    hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with x hx hs hl hv hcx hrx
  obtain ⟨hv1,hbl,_,_,hp,hm,ht,ha⟩ := hx
  have hp' : 0 < ((P x).card:ℝ) := (exp_pos _).trans_le hp
  have hm' : 0 < ((s x).card:ℝ) := lt_of_lt_of_le (by positivity) hm
  have hvl : v x ≤ L x := le_of_lt (by simpa using (div_lt_iff₀ hl).mp hv)
  have hk := partner_ceiling_collision _ _ _ _ hl hv1 hvl hs.2.1
    (hs.2.2.trans (by norm_num)) hbl hm
  exact partner_source_to_pool _ _ _ _ _ _ _ _ _ (by exact_mod_cast hp') (by exact_mod_cast hm')
    hk hv1 hs.2.1 hs.2.2 hcx.le hR hrx.le hE ht ha

end PrimeShifts
