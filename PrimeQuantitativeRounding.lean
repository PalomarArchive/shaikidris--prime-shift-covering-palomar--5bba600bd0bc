module
public import PrimeQuantitativeRateLimit

@[expose] public section

/-! # Integer rounding at growing and bounded intensities -/

namespace PrimeShifts

open Filter Real Asymptotics
open scoped Topology

/-- The reciprocal of the leading budget scale `L v / log (L/v)`. -/
noncomputable def quantitativeBudgetNormalizer (X v : ℝ) : ℝ :=
  quantitativeLogBudgetScale X v / (log X*v)

private theorem quantitative_normalizer_tendsto_zero {ι : Type*} {l : Filter ι}
    (X v : ι → ℝ) (c : ℝ) (hc : 0 < c) (hX : Tendsto X l atTop)
    (hv : ∀ᶠ x in l, 1 ≤ v x ∧ v x ≤ c*partnerIntensityMax (X x)) :
    Tendsto (fun x => quantitativeBudgetNormalizer (X x) (v x)) l (𝓝 0) := by
  have ht := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_log_atTop.comp hX)
  apply squeeze_zero' _ _ ht
  · filter_upwards [hv,hX.eventually (eventually_gt_atTop (1:ℝ)),
      hX.eventually (quantitative_cutoff_log_error c 1 hc (by norm_num))] with x hvx hx hscale
    have hD := (hscale (v x) hvx.1 hvx.2).1.trans_le (hscale (v x) hvx.1 hvx.2).2.1
    exact div_nonneg hD.le (mul_nonneg (log_pos hx).le (zero_le_one.trans hvx.1))
  · filter_upwards [hv,hX.eventually (eventually_gt_atTop (1:ℝ)),
      hX.eventually (quantitative_cutoff_log_error c 1 hc (by norm_num))] with x hvx hx hscale
    obtain ⟨h₁,h₂,h₃,_⟩ := hscale (v x) hvx.1 hvx.2
    unfold quantitativeBudgetNormalizer
    rw [← div_div]
    exact (div_le_self (div_nonneg (h₁.trans_le h₂).le (log_pos hx).le) hvx.1).trans
      (div_le_div_of_nonneg_right h₃ (log_pos hx).le)

private theorem quantitative_normalized_ceil {ι : Type*} {l : Filter ι}
    (f g : ι → ℝ) (k : ℝ) (hfg : Tendsto (fun x => f x*g x) l (𝓝 k))
    (hg : Tendsto g l (𝓝 0)) (hf₀ : ∀ᶠ x in l, 0 ≤ f x) (hg₀ : ∀ᶠ x in l, 0 ≤ g x) :
    Tendsto (fun x => (⌈f x⌉₊:ℝ)*g x) l (𝓝 k) := by
  have hUpper := hfg.add hg
  rw [add_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hfg hUpper ?_ ?_
  · filter_upwards [hg₀] with x hx
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hx
  · filter_upwards [hf₀,hg₀] with x hf hg
    exact (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hf).le hg).trans_eq (by ring)

/-- The actual `ceil (v/b)` sample size of the partner law has the sharp
leading constant throughout the whole intensity range, including bounded `v`. -/
theorem quantitative_partner_sample_size_limit {ι : Type*} {l : Filter ι}
    (X v : ι → ℝ) (w : ι → ℕ) (c : ℝ) (hc : 0 < c) (hX : Tendsto X l atTop)
    (hv : ∀ᶠ x in l, 1 ≤ v x ∧ v x ≤ c*partnerIntensityMax (X x))
    (hw : ∀ᶠ x in l, QuantitativeLargestPrimorial (quantitativePrimorialExponent (X x) (v x)) (w x)) :
    Tendsto (fun x => (⌈v x / partnerBaseRate (log (X x)) (w x)⌉₊:ℝ)*
      quantitativeBudgetNormalizer (X x) (v x)) l (𝓝 (exp (-eulerMascheroniConstant))) := by
  refine quantitative_normalized_ceil _ _ _ ?_ (quantitative_normalizer_tendsto_zero X v c hc hX hv) ?_ ?_
  · apply (quantitative_inverse_rate_limit X v w c hc hX hv hw).congr'
    filter_upwards [hv] with x hx
    have hv₀ : 0 < v x := zero_lt_one.trans_le hx.1
    unfold quantitativeBudgetNormalizer
    field_simp [hv₀.ne']
  · filter_upwards [hw,hv,hX.eventually (eventually_gt_atTop (1:ℝ))] with x hw hv hx
    have hL := log_pos hx
    unfold partnerBaseRate
    exact div_nonneg (zero_le_one.trans hv.1) (by positivity)
  · filter_upwards [hv,hX.eventually (eventually_gt_atTop (1:ℝ)),
      hX.eventually (quantitative_cutoff_log_error c 1 hc (by norm_num))] with x hvx hx hscale
    obtain ⟨h₁,h₂,_,_⟩ := hscale (v x) hvx.1 hvx.2
    exact div_nonneg (h₁.trans_le h₂).le (mul_nonneg (log_pos hx).le (zero_le_one.trans hvx.1))

/-- The additional `log 2` pays for the discarded sources, and the
factor `1-2/L` is the finite lower rate. Both corrections disappear in
the leading coefficient at growing intensities. -/
theorem quantitative_coverage_budget_limit {ι : Type*} {l : Filter ι}
    (X v : ι → ℝ) (w : ι → ℕ) (c : ℝ) (hc : 0 < c) (hX : Tendsto X l atTop)
    (hv : ∀ᶠ x in l, 1 ≤ v x ∧ v x ≤ c*partnerIntensityMax (X x)) (hvLimit : Tendsto v l atTop)
    (hw : ∀ᶠ x in l, QuantitativeLargestPrimorial (quantitativePrimorialExponent (X x) (v x)) (w x)) :
    Tendsto (fun x => (⌈(v x+log 2)/((1-2/log (X x))*partnerBaseRate (log (X x)) (w x))⌉₊:ℝ)*
      quantitativeBudgetNormalizer (X x) (v x)) l (𝓝 (exp (-eulerMascheroniConstant))) := by
  have hV : Tendsto (fun x => log 2 / v x) l (𝓝 0) := tendsto_const_nhds.div_atTop hvLimit
  have hL : Tendsto (fun x => 2/log (X x)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp hX)
  have hCor := (hV.const_add 1).div (hL.const_sub 1) (by norm_num)
  simp only [add_zero,sub_zero,div_one] at hCor
  have hRaw := (quantitative_inverse_rate_limit X v w c hc hX hv hw).mul hCor
  rw [mul_one] at hRaw
  refine quantitative_normalized_ceil _ _ _ (hRaw.congr' ?_)
    (quantitative_normalizer_tendsto_zero X v c hc hX hv) ?_ ?_
  · filter_upwards [hw,hv,(tendsto_log_atTop.comp hX).eventually (eventually_gt_atTop (2:ℝ))]
      with x hw hv hx
    let b := partnerBaseRate (log (X x)) (w x)
    let D := quantitativeLogBudgetScale (X x) (v x)
    have hw₀ : 0 < w x := hw.chosen.admissible.1
    have hφ := Nat.totient_pos.mpr hw₀
    change 2 < log (X x) at hx
    have hL₀ : 0 < log (X x) := by linarith
    have hb : 0 < b := by unfold b partnerBaseRate; positivity
    have hh : 0 < 1-2/log (X x) := sub_pos.mpr ((div_lt_one hL₀).mpr hx)
    have hv₀ : 0 < v x := zero_lt_one.trans_le hv.1
    change b⁻¹ * D / log (X x) * ((1+log 2/v x)/(1-2/log (X x))) =
      (v x+log 2)/((1-2/log (X x))*b)*(D/(log (X x)*v x))
    field_simp [hb.ne',hh.ne',hL₀.ne',hv₀.ne']
  · filter_upwards [hw,hv,(tendsto_log_atTop.comp hX).eventually (eventually_gt_atTop (2:ℝ))]
      with x hw hv hx
    have hw₀ : 0 < w x := hw.chosen.admissible.1
    have hφ := Nat.totient_pos.mpr hw₀
    change 2 < log (X x) at hx
    have hL₀ : 0 < log (X x) := by linarith
    have hh : 0 < 1-2/log (X x) := sub_pos.mpr ((div_lt_one hL₀).mpr hx)
    unfold partnerBaseRate
    exact div_nonneg (add_nonneg (zero_le_one.trans hv.1) (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))) (by positivity)
  · filter_upwards [hv,hX.eventually (eventually_gt_atTop (1:ℝ)),
      hX.eventually (quantitative_cutoff_log_error c 1 hc (by norm_num))] with x hvx hx hscale
    obtain ⟨h₁,h₂,_,_⟩ := hscale (v x) hvx.1 hvx.2
    exact div_nonneg (h₁.trans_le h₂).le (mul_nonneg (log_pos hx).le (zero_le_one.trans hvx.1))

end PrimeShifts
