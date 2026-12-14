module
public import PartnerCubeRootLimit
public import PartnerProgressionPool
@[expose] public section

/-!
# Relative Poisson law on the prescribed three-quarter block

The same source lower bound as in Theorem 1 suffices here. The
other input concerns a single shift drawn from the actual pool. The
modulus may be any positive divisor of a primorial under the cutoff.
-/

namespace PrimeShifts
open Finset Real Filter
open scoped Topology

noncomputable def partnerBlock (X : ℝ) := primesInBlock X (X ^ (3/4:ℝ))

noncomputable def partnerIntensityMax (X : ℝ) :=
  (log X / log (log X)) ^ (1/3:ℝ)

private theorem partner_source_size (hP : ShortIntervalPrimeSupply (3/4)) :
    ∀ᶠ X : ℝ in atTop, exp (log X/2) ≤ (partnerBlock X).card := by
  obtain ⟨c,hc,h⟩ := hP
  have hl : Tendsto (fun L : ℝ => log L/L) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  filter_upwards [h,eventually_gt_atTop 1,tendsto_log_atTop.eventually
    (eventually_ge_atTop (-8*log c)),
    tendsto_log_atTop.eventually (hl.eventually (gt_mem_nhds
      (show (0:ℝ) < 1/8 by norm_num)))] with X hp hx ha hb
  have hL := log_pos hx
  have hx' := zero_lt_one.trans hx
  refine le_trans ?_ hp
  rw [← mul_div_assoc, le_div_iff₀ hL]
  have h1 : log X/2 + log (log X) ≤ log c + log X * (3/4) := by
    linarith only [ha,(div_lt_iff₀ hL).mp hb]
  simpa only [exp_add,exp_log hL,exp_log hc,rpow_def_of_pos hx'] using exp_le_exp.mpr h1

theorem partner_cube_range (X c₀ v : ℝ) (hx : 1 < log X)
    (hv : v ≤ c₀ * partnerIntensityMax X) (hv0 : 1 ≤ v) :
    v^3 * log (log X) ≤ c₀^3 * log X := by
  have ha := log_pos hx
  have hl := zero_lt_one.trans hx
  have he : partnerIntensityMax X ^ 3 = log X / log (log X) := by
    unfold partnerIntensityMax
    rw [← rpow_mul_natCast (div_nonneg hl.le ha.le)]
    norm_num
  have ht := pow_le_pow_left₀ (zero_le_one.trans hv0) hv 3
  rw [mul_pow,he] at ht
  rw [← le_div_iff₀ ha, mul_div_assoc]
  exact ht

/-- The filter can range over all admissible pairs (X,v), with X
tending to infinity. The hit and overlap hypotheses are deterministic
properties of a single draw, with the discard error tending to zero. -/
theorem partner_prescribed_block_of_source_estimates {ι : Type*} {l : Filter ι}
    (X v τ : ι → ℝ) (w : ι → ℕ) (A : ι → Finset ℕ) (β C c₀ R E : ℝ)
    (hβ : 0 < β) (hC : 1 ≤ C) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hP : ShortIntervalPrimeSupply (3/4))
    (hX : Tendsto X l atTop) (hτ : Tendsto τ l (𝓝 0))
    (h : ∀ᶠ x in l, 1 ≤ v x ∧ v x ≤ c₀ * partnerIntensityMax (X x) ∧
      PartnerModulus (X x) (v x) (w x) ∧ 0 ≤ τ x ∧
      PartnerSourceEstimates (partnerBlock (X x)) (A x) (partnerProgressionPool (X x) β (w x))
        C (v x) (partnerBaseRate (log (X x)) (w x)) (τ x) R E) :
    ∀ z : ℝ, 0 < z → Tendsto (fun x =>
      partnerFailure (partnerBlock (X x)) (partnerProgressionPool (X x) β (w x))
        ⌈v x / partnerBaseRate (log (X x)) (w x)⌉₊ C (v x) z) l (𝓝 0) := by
  obtain ⟨Γ,hg⟩ := partner_modulus_bounds β hβ
  refine partner_cube_root_limit (fun x => partnerBlock (X x)) A
    (fun x => partnerProgressionPool (X x) β (w x)) (fun x => log (X x))
    (fun x => partnerBaseRate (log (X x)) (w x)) v τ C R E (c₀^3) Γ hC hR hE
    (tendsto_log_atTop.comp hX) hτ ?_
  filter_upwards [h,hX.eventually (partner_source_size hP),hX.eventually hg,
    hX.eventually (tendsto_log_atTop.eventually (eventually_gt_atTop 1))] with x hx hp hg' hl
  obtain ⟨hv,hv',hw,ht,hs⟩ := hx
  obtain ⟨hlo,hhi,hm⟩ := hg' (v x) hv (w x) hw
  exact ⟨hv,hlo,hhi,partner_cube_range _ _ _ hl hv' hv,hp,hm,ht,hs⟩

end PrimeShifts
