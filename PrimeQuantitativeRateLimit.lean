module
public import PrimeQuantitativePrimorial

@[expose] public section

/-! # The moving cutoff and the normalized inverse rate -/

namespace PrimeShifts

open Filter Real Asymptotics
open scoped Topology

/-- The logarithmic scale in the budget. It is positive throughout the
admissible intensity range for every sufficiently large block. -/
noncomputable def quantitativeLogBudgetScale (X v : ℝ) : ℝ := log (log X/v)

/-- The comparison with the actual primorial cutoff is uniform even when
`v` remains bounded above. The assumptions admit the entire range `v ≥ 1`. -/
theorem quantitative_cutoff_log_error (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, 1 ≤ v → v ≤ c*partnerIntensityMax X →
      let D := quantitativeLogBudgetScale X v
      let t := quantitativePrimorialExponent X v
      0 < log t ∧ log t ≤ D ∧ D ≤ log (log X) ∧ |D/log t-1| < ε := by
  have hA := tendsto_log_atTop.comp tendsto_log_atTop
  have hLittle : Tendsto (fun a : ℝ => (2*log a+log 2)/a) atTop (𝓝 0) := by
    have h := isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h' : Tendsto (fun a : ℝ => log 2/a) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hh := (h.const_mul 2).add h'
    simp only [mul_zero,add_zero] at hh
    apply hh.congr'
    exact Eventually.of_forall (fun a => by simp only [mul_div_assoc,add_div,id_eq])
  filter_upwards [hA.eventually (eventually_ge_atTop (1:ℝ)),
    tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ)),partner_cutoff_lower c hc,
    (hLittle.comp hA).eventually (gt_mem_nhds (show 0 < ε/3 by positivity))]
    with X hA₀ hL hcut hsmall v hv hv'
  let L := log X
  let A := log L
  let t := quantitativePrimorialExponent X v
  let D := quantitativeLogBudgetScale X v
  have hL₀ : 0 < L := zero_lt_one.trans hL
  have hA₁ : 1 ≤ A := hA₀
  have hApos : 0 < A := zero_lt_one.trans_le hA₁
  have hv₀ : 0 < v := zero_lt_one.trans_le hv
  have ht₀ : 0 < t := (rpow_pos_of_pos hL₀ _).trans_le (hcut v hv hv')
  have hTL := log_le_log (rpow_pos_of_pos hL₀ (1/3:ℝ)) (hcut v hv hv')
  change log (L^(1/3:ℝ)) ≤ log t at hTL
  rw [log_rpow hL₀] at hTL
  have hTL' : A/3 ≤ log t := by linarith only [hTL]
  have htL : 0 < log t := (by positivity : 0 < A/3).trans_le hTL'
  have hD : D = A-log v := log_div hL₀.ne' hv₀.ne'
  have hT : log t = A-(2*log A + log (1+v)) := by
    unfold t quantitativePrimorialExponent
    change log (L/(A^2*(1+v))) = _
    rw [log_div hL₀.ne' (by positivity),log_mul (by positivity) (by positivity),log_pow]
    norm_num [A]
  have hMin : log v ≤ log (1+v) := log_le_log hv₀ (by linarith)
  have hMax : log (1+v) ≤ log 2 + log v := by
    rw [← log_mul (by norm_num) hv₀.ne']
    exact log_le_log (by positivity) (by linarith)
  have hDD : log t ≤ D := by linarith only [hD,hT,hMin,log_nonneg hA₁]
  have hDiff : D-log t ≤ 2*log A+log 2 := by linarith only [hD,hT,hMax]
  have hSmall' : (2*log A+log 2)/A < ε/3 := hsmall
  have hErr : D-log t < ε*log t :=
    hDiff.trans_lt (((div_lt_iff₀ hApos).mp hSmall').trans_le
      (by linarith only [mul_le_mul_of_nonneg_left hTL' hε.le]))
  refine ⟨htL,hDD,by linarith only [hD,log_nonneg hv],?_⟩
  rw [show D/log t-1 = (D-log t)/log t by field_simp [htL.ne'],
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hDD) htL.le)]
  exact (div_lt_iff₀ htL).mpr hErr

private theorem quantitative_cutoff_tendsto {ι : Type*} {l : Filter ι}
    (X v : ι → ℝ) (c : ℝ) (hc : 0 < c) (hX : Tendsto X l atTop)
    (hv : ∀ᶠ x in l, 1 ≤ v x ∧ v x ≤ c*partnerIntensityMax (X x)) :
    Tendsto (fun x => quantitativePrimorialExponent (X x) (v x)) l atTop := by
  have h := (tendsto_rpow_atTop (show (0:ℝ)<1/3 by norm_num)).comp (tendsto_log_atTop.comp hX)
  apply tendsto_atTop.2
  intro a
  filter_upwards [h.eventually_ge_atTop a,hX.eventually (partner_cutoff_lower c hc),hv] with x ha ht hv'
  exact ha.trans (ht (v x) hv'.1 hv'.2)

/-- The normalization `b⁻¹ log(L/v)/L` converges to the exact Mertens
constant along any family of admissible block starts and intensities. -/
theorem quantitative_inverse_rate_limit {ι : Type*} {l : Filter ι}
    (X v : ι → ℝ) (w : ι → ℕ) (c : ℝ) (hc : 0 < c) (hX : Tendsto X l atTop)
    (hv : ∀ᶠ x in l, 1 ≤ v x ∧ v x ≤ c*partnerIntensityMax (X x))
    (hw : ∀ᶠ x in l, QuantitativeLargestPrimorial (quantitativePrimorialExponent (X x) (v x)) (w x)) :
    Tendsto (fun x => (partnerBaseRate (log (X x)) (w x))⁻¹ *
      quantitativeLogBudgetScale (X x) (v x) / log (X x)) l (𝓝 (exp (-eulerMascheroniConstant))) := by
  let t (x : ι) := quantitativePrimorialExponent (X x) (v x)
  let D (x : ι) := quantitativeLogBudgetScale (X x) (v x)
  let k := exp (-eulerMascheroniConstant)
  have hT : Tendsto t l atTop := quantitative_cutoff_tendsto X v c hc hX hv
  have hratio : Tendsto (fun x => D x/log (t x)) l (𝓝 1) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hX.eventually (quantitative_cutoff_log_error c ε hc hε),hv] with x h hvx
    simpa only [Real.dist_eq] using (h (v x) hvx.1 hvx.2).2.2.2
  have hM : Tendsto (fun x => (((w x).totient:ℝ)/w x)*log (t x)) l (𝓝 k) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hT.eventually (quantitative_largest_primorial_mertens ε hε),hw] with x h hx
    simpa only [Real.dist_eq] using h (w x) hx
  have hh := hM.mul hratio
  rw [mul_one] at hh
  apply hh.congr'
  filter_upwards [hw,hX.eventually (quantitative_cutoff_log_error c 1 hc (by norm_num)),hv,
    hX.eventually (eventually_gt_atTop (1:ℝ))] with x hw htab hvr hx
  have hw₀ : 0 < w x := hw.chosen.admissible.1
  have hwR : 0 < (w x:ℝ) := Nat.cast_pos.mpr hw₀
  have hφ : 0 < ((w x).totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hw₀)
  have ht : 0 < log (t x) := (htab (v x) hvr.1 hvr.2).1
  have hl := log_pos hx
  unfold partnerBaseRate
  change ((w x).totient:ℝ)/w x * log (t x) * (D x/log (t x)) =
    ((w x:ℝ)/(w x).totient/log (X x))⁻¹ * D x/log (X x)
  field_simp [hwR.ne',hφ.ne',ht.ne',hl.ne']

end PrimeShifts
