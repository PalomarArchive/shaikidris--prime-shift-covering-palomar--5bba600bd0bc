module
public import PartnerWindowBudget
@[expose] public section

/-!
# A single exceptional-set input for the relative law

Both the count of source primes and the exceptional-source estimate
are consequences of the same deterministic sum over starting integers
and reduced classes. This proof does not assume pair independence.
-/

namespace PrimeShifts
open Finset Real Filter
open scoped Topology

private theorem partner_supply_scale :
    ∀ᶠ X : ℝ in atTop, exp (log X/2) ≤ X^(3/4:ℝ) / (8*log X) := by
  have hl : Tendsto (fun L : ℝ => log L/L) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually
    (eventually_ge_atTop (8*log 8)),
    tendsto_log_atTop.eventually (hl.eventually (gt_mem_nhds
      (show (0:ℝ) < 1/8 by norm_num)))] with X hx ha hb
  have hL := log_pos hx
  have hx' := zero_lt_one.trans hx
  rw [le_div_iff₀ (by positivity : 0 < 8*log X)]
  have ht : log X/2 + (log 8 + log (log X)) ≤ log X * (3/4) := by
    linarith only [ha,(div_lt_iff₀ hL).mp hb]
  simpa only [exp_add,exp_log hL,exp_log (by norm_num : (0:ℝ) < 8),
    rpow_def_of_pos hx'] using exp_le_exp.mpr ht

theorem partner_prescribed_block_of_window_misses {ι : Type*} {l : Filter ι}
    (X v τ : ι → ℝ) (w : ι → ℕ) (β C c₀ : ℝ)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hC : 1 ≤ C) (hc : 0 < c₀)
    (hX : Tendsto X l atTop) (hτ : Tendsto τ l (𝓝 0))
    (h : ∀ᶠ i in l, 1 ≤ v i ∧ v i ≤ c₀ * partnerIntensityMax (X i) ∧
      PartnerChosenModulus (X i) (v i) (w i) ∧ 0 ≤ τ i ∧
      partnerBlockMisses (X i) β (w i) * log (X i) ≤
        τ i * ((w i).totient * (X i)^(3/4:ℝ) * exp (-((1+C*log C)*v i)))) :
    ∀ z : ℝ, 0 < z → Tendsto (fun i =>
      partnerFailure (partnerBlock (X i)) (partnerProgressionPool (X i) β (w i))
        ⌈v i / partnerBaseRate (log (X i)) (w i)⌉₊ C (v i) z) l (𝓝 0) := by
  let P (i : ι) := partnerBlock (X i)
  let s (i : ι) := partnerProgressionPool (X i) β (w i)
  let L (i : ι) := log (X i)
  let b (i : ι) := partnerBaseRate (L i) (w i)
  let A (i : ι) := partnerAccurate (P i) (s i) (L i) (b i)
  obtain ⟨E,hE,he⟩ := partner_overlap_bound β c₀ hβ hβ' hc
  obtain ⟨Γ,hΓ⟩ := partner_modulus_bounds β hβ
  have ht := hτ.const_mul 8
  rw [mul_zero] at ht
  refine partner_cube_root_limit P A s L b v (fun i => 8*τ i) C 2 E (c₀^3) Γ
    hC (by norm_num) hE.le (tendsto_log_atTop.comp hX) ht ?_
  filter_upwards [h,hX.eventually he,hX.eventually hΓ,
    hX.eventually (partner_length_bounds β hβ),hX.eventually (partner_modulus_small 1 zero_lt_one),
    hX.eventually partner_supply_scale,hX.eventually (eventually_gt_atTop 1),
    hX.eventually (tendsto_log_atTop.eventually (eventually_gt_atTop 2)),
    hτ.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with i hi he hg hm hw' hp hx hl₂ ht'
  have hl : 1 < log (X i) := by linarith
  obtain ⟨hv,hv',hw,ht₀,hbudget⟩ := hi
  have hw₀ := hw.admissible
  have hwX : ((w i):ℝ) ≤ X i := by
    simpa only [mul_one,exp_log (zero_lt_one.trans hx)] using hw' (v i) hv (w i) hw₀
  obtain ⟨hlo,hhi,hcard⟩ := hg (v i) hv (w i) hw₀
  have hm' := (hm (v i) hv (w i) hw₀).1
  obtain ⟨hP,hs⟩ := partner_supply_and_rates (X i) β C (v i) (τ i) (w i)
    hx.le hl₂.le hw₀.1 hwX (lt_of_lt_of_le (by decide : 0 < 2) hm') hC hv ht₀ ht'.le hbudget
  refine ⟨hv,hlo,hhi,partner_cube_range _ _ _ hl hv' hv,hp.trans hP,hcard,
    by positivity,hs.good,hs.bad,?_,?_⟩
  · intro p hpa
    have hL : 0 < L i := zero_lt_one.trans hl
    have hb : 0 < b i := pos_of_mul_pos_left (zero_lt_one.trans_le hlo) hL.le
    refine (hs.hit p hpa).trans ?_
    change 2*b i / L i ≤ 2*(b i)^2
    rw [div_le_iff₀ hL]
    change 1 ≤ b i * L i at hlo
    linarith only [mul_le_mul_of_nonneg_left hlo hb.le]
  · intro p hpa q hqa hpq
    exact he (v i) hv hv' (w i) hw p (hs.good hpa) q (hs.good hqa) hpq

end PrimeShifts
