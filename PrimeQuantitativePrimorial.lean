module
public import PrimeShifts.ChallengeDefs
public import PartnerChosenModulus
public import PNTSharpPrimorial
public import PrimeNumberTheoremAnd.Consequences

@[expose] public section

/-! # Mertens normalization at the selected largest primorial -/

namespace PrimeShifts

open Finset Filter Real Asymptotics
open scoped Topology

/-- The logarithm of the Appendix B modulus cutoff. -/
noncomputable def quantitativePrimorialExponent (X v : ℝ) : ℝ :=
  log X / ((log (log X))^2 * (1+v))

/-- An undeleted maximal primorial at the actual moving cutoff. -/
noncomputable def quantitativeSelectedModulus (X v : ℝ) : ℕ :=
  if h : 0 ≤ quantitativePrimorialExponent X v then
    (quantitativeLargestPrimorial_exists _ h).choose else 1

theorem quantitativeSelectedModulus_spec {X v : ℝ} (hL : 1 < log X) (hv : 1 ≤ v) :
    QuantitativeLargestPrimorial (quantitativePrimorialExponent X v)
      (quantitativeSelectedModulus X v) := by
  have hA : 0 < log (log X) := log_pos hL
  have h₀ : 0 ≤ quantitativePrimorialExponent X v := by
    unfold quantitativePrimorialExponent
    positivity
  simpa [quantitativeSelectedModulus,h₀] using (quantitativeLargestPrimorial_exists _ h₀).choose_spec

theorem QuantitativeLargestPrimorial.chosen {X v : ℝ} {w : ℕ}
    (hw : QuantitativeLargestPrimorial (quantitativePrimorialExponent X v) w) :
    PartnerChosenModulus X v w := by
  obtain ⟨⟨n,rfl⟩,hw,hmax⟩ := hw
  exact ⟨n,hw,hmax,Or.inl rfl⟩

private theorem quantitative_primorial_ratio_anti (i j : ℕ) (hij : primorial i ≤ primorial j) :
    ((primorial j).totient:ℝ)/primorial j ≤ ((primorial i).totient:ℝ)/primorial i := by
  rcases le_total i j with h | h
  · rw [primorial_totient_div,primorial_totient_div]
    apply prod_le_prod_of_subset_of_le_one₀
    · intro p hp
      obtain ⟨hp,hp'⟩ := Nat.mem_primesLE.mp hp
      exact Nat.mem_primesLE.mpr ⟨hp.trans h,hp'⟩
    · intro p hp
      have hp' : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
      exact sub_nonneg.mpr (div_le_self (by norm_num) hp')
    · exact fun _ _ _ => sub_le_self _ (by positivity)
  · rw [le_antisymm hij (primorial_mono h)]

private theorem quantitative_mertens_scaled (d : ℝ) (hd : 0 < d) :
    Tendsto (fun t : ℝ => (((primorial ⌊d*t⌋₊).totient:ℝ)/primorial ⌊d*t⌋₊) * log t)
      atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  have hscale : Tendsto (fun t : ℝ => d*t) atTop atTop :=
    tendsto_id.const_mul_atTop hd
  have hM := ((isLittleO_one_iff ℝ).mp Mertens.E₃.bound').comp hscale
  have hSmall : Tendsto (fun t : ℝ => log d / log t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have hRatio : Tendsto (fun t : ℝ => log (d*t)/log t) atTop (𝓝 1) := by
    have h' : Tendsto (fun t : ℝ => log d/log t+1) atTop (𝓝 1) := by
      simpa only [zero_add] using hSmall.add_const 1
    apply h'.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    rw [log_mul hd.ne' (zero_lt_one.trans ht).ne', add_div, div_self (log_pos ht).ne']
  have hh := ((hM.rexp.const_mul (exp (-eulerMascheroniConstant))).div hRatio (by norm_num))
  simp only [exp_zero,mul_one,div_one] at hh
  apply hh.congr'
  filter_upwards [hscale.eventually (eventually_gt_atTop (1:ℝ)),eventually_gt_atTop (1:ℝ)]
    with t ht hT
  rw [primorial_totient_div_mertens _ ht]
  change exp (-eulerMascheroniConstant)*exp (Mertens.E₃ (d*t))/(log (d*t)/log t) =
    exp (-eulerMascheroniConstant)*exp (Mertens.E₃ (d*t))/log (d*t)*log t
  field_simp [(log_pos ht).ne',(log_pos hT).ne']

/-- Mertens' leading constant is uniform over all possible index witnesses
for the largest primorial, with both sides of the limit. -/
theorem quantitative_largest_primorial_mertens (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ w : ℕ, QuantitativeLargestPrimorial t w →
      |((w.totient:ℝ)/w)*log t - exp (-eulerMascheroniConstant)| < ε := by
  let k := exp (-eulerMascheroniConstant)
  have hθ : Tendsto (fun t : ℝ => Chebyshev.theta t/t) atTop (𝓝 1) := by
    have hh := (isEquivalent_iff_tendsto_one (u := Chebyshev.theta) (v := id)
      (eventually_ne_atTop (0:ℝ))).mp chebyshev_asymptotic
    change Tendsto (fun t : ℝ => Chebyshev.theta t/t) atTop (𝓝 1) at hh
    exact hh
  have hUp := hθ.eventually (gt_mem_nhds (show (1:ℝ)<(3/2:ℝ) by norm_num))
  have hLow := hθ.eventually (lt_mem_nhds (show (3/4:ℝ)<1 by norm_num))
  have ht₁ : Tendsto (fun t : ℝ => (1/2:ℝ)*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have ht₂ : Tendsto (fun t : ℝ => (2:ℝ)*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [ht₁.eventually hUp,ht₂.eventually hLow,eventually_gt_atTop (1:ℝ),
    (quantitative_mertens_scaled (1/2) (by norm_num)).eventually (gt_mem_nhds (show k < k+ε by linarith)),
    (quantitative_mertens_scaled 2 (by norm_num)).eventually (lt_mem_nhds (show k-ε < k by linarith))]
    with t hUp hLow ht hM₁ hM₂ w hw
  let i := ⌊(1/2:ℝ)*t⌋₊
  let j := ⌊(2:ℝ)*t⌋₊
  have hi : (primorial i:ℝ) ≤ exp t := by
    have h := (div_lt_iff₀ (show 0 < (1/2:ℝ)*t by positivity)).mp hUp
    rw [Chebyshev.theta_eq_log_primorial] at h
    apply (log_le_iff_le_exp (by exact_mod_cast primorial_pos i)).mp
    linarith only [h,ht]
  have hj : exp t < (primorial j:ℝ) := by
    have h := (lt_div_iff₀ (show 0 < (2:ℝ)*t by positivity)).mp hLow
    rw [Chebyshev.theta_eq_log_primorial] at h
    apply (lt_log_iff_exp_lt (by exact_mod_cast primorial_pos j)).mp
    linarith only [h,ht]
  obtain ⟨⟨n,rfl⟩,hn,hmax⟩ := hw
  have hl := quantitative_primorial_ratio_anti i n (hmax i hi)
  have hu := quantitative_primorial_ratio_anti n j (Nat.cast_le.mp (hn.trans hj.le))
  have hlt := log_pos ht
  have hlo := mul_le_mul_of_nonneg_right hu hlt.le
  have hhi := mul_le_mul_of_nonneg_right hl hlt.le
  change ((primorial i).totient:ℝ)/primorial i * log t < k+ε at hM₁
  change k-ε < ((primorial j).totient:ℝ)/primorial j * log t at hM₂
  exact abs_lt.mpr ⟨by linarith only [hlo,hM₂],by linarith only [hhi,hM₁]⟩

end PrimeShifts
