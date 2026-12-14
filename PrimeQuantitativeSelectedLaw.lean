module
public import PrimeQuantitativeSelectedBudget

@[expose] public section

/-! # Nonempty sampling and the leading constant for the selected list -/

namespace PrimeShifts

open Finset Filter Real
open scoped Topology

/-- The specified number of distinct shifts exists before invoking the
grid estimate. It satisfies even the square-capacity requirement of the
comparison with independent sampling. -/
theorem quantitative_partner_sample_capacity (β c : ℝ) (hβ : 0 < β) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, 1 ≤ v → v ≤ c*partnerIntensityMax X →
      ∀ w : ℕ, PartnerModulus X v w →
        ⌈v/partnerBaseRate (log X) w⌉₊^2 ≤ (partnerProgressionPool X β w).card := by
  obtain ⟨Γ,hMod⟩ := partner_modulus_bounds β hβ
  have hpow := (tendsto_rpow_atTop (show (0:ℝ)<2/3 by norm_num)).comp tendsto_log_atTop
  filter_upwards [hMod,hpow.eventually_ge_atTop c,
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop (1:ℝ))]
    with X hMod hpow hL hA v hv hv' w hw
  let L := log X
  let b := partnerBaseRate L w
  let K := ⌈v/b⌉₊
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hA₀ : 0 < log L := zero_lt_one.trans_le hA
  have hV : v ≤ L := by
    have hu : partnerIntensityMax X ≤ L^(1/3:ℝ) := rpow_le_rpow
      (div_nonneg hL₀.le hA₀.le) (div_le_self hL₀.le hA) (by norm_num)
    have hp : c ≤ L^(2/3:ℝ) := hpow
    refine (hv'.trans (mul_le_mul_of_nonneg_left hu hc.le)).trans ?_
    exact (mul_le_mul_of_nonneg_right hp (rpow_nonneg hL₀.le _)).trans_eq
      (by rw [← rpow_add hL₀,show (2/3+1/3:ℝ)=1 by norm_num,rpow_one])
  obtain ⟨hLo,_,hPool⟩ := hMod v hv w hw
  have hb : 0 < b := pos_of_mul_pos_left (zero_lt_one.trans_le hLo) hL₀.le
  have hInv : 1/b ≤ L := (div_le_iff₀ hb).mpr (by simpa only [mul_comm] using hLo)
  have hK : (K:ℝ) ≤ 2*L^2 := by
    have hRaw : v/b ≤ L^2 := by
      rw [div_eq_mul_one_div,pow_two]
      exact mul_le_mul hV hInv (by positivity) hL₀.le
    apply (Nat.ceil_lt_add_one (div_nonneg (zero_le_one.trans hv) hb.le)).le.trans
    linarith only [hRaw,one_le_pow₀ (show (1:ℝ) ≤ L from hL) (n := 2)]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow]
  exact ((pow_le_pow_left₀ (Nat.cast_nonneg _) hK 2).trans_eq (by ring : (2*L^2)^2 = 4*L^4)).trans hPool

/-- Equation (3.3) with the exact selected modulus and exact sample size.
The probability statement uses its genuine nonempty sample space. The
same statement includes the sharp sample-size coefficient for bounded
and growing intensities. -/
theorem three_quarter_partner_law_of_selected_energy {β a B : ℝ}
    (hβ : 37/100 < β) (hβ' : β < 3/4) (ha : 0 < a) (hB : 0 ≤ B)
    (hEnergy : QuantitativeSelectedEnergy β a B) (C : ℝ) (hC : 1 ≤ C) :
    ∃ scale : ℝ, 0 < scale ∧ ∀ v : ℝ → ℝ,
      (∀ᶠ X : ℝ in atTop, 1 ≤ v X ∧ v X ≤ scale*partnerIntensityMax X) →
      let w (X : ℝ) := quantitativeSelectedModulus X (v X)
      let K (X : ℝ) := ⌈v X / partnerBaseRate (log X) (w X)⌉₊
      (∀ z : ℝ, 0 < z → Tendsto (fun X =>
        partnerFailure (partnerBlock X) (partnerProgressionPool X β (w X)) (K X) C (v X) z)
        atTop (𝓝 0)) ∧
      Tendsto (fun X => (K X:ℝ)*quantitativeBudgetNormalizer X (v X))
        atTop (𝓝 (exp (-eulerMascheroniConstant))) ∧
      (∀ᶠ X : ℝ in atTop, 0 < (partnerBlock X).card ∧
        ((partnerProgressionPool X β (w X)).powersetCard (K X)).Nonempty) := by
  let D := 1+C*log C
  let scale := min 1 (a/(2*D))
  have hβ₀ : 0 < β := by linarith
  have hD : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hC) (log_nonneg hC))
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hscale : 0 < scale := lt_min zero_lt_one (by positivity)
  have hs' : scale ≤ a/2 := (min_le_right _ _).trans (by
    rw [← div_div]
    exact div_le_self (by positivity) hD)
  refine ⟨scale,hscale,?_⟩
  intro v hv
  let w (X : ℝ) := quantitativeSelectedModulus X (v X)
  let K (X : ℝ) := ⌈v X/partnerBaseRate (log X) (w X)⌉₊
  have hw : ∀ᶠ X in atTop, QuantitativeLargestPrimorial (quantitativePrimorialExponent X (v X)) (w X) := by
    filter_upwards [hv,tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))] with X hx hL
    exact quantitativeSelectedModulus_spec hL hx.1
  have hData : ∀ᶠ X in atTop, 1 ≤ v X ∧ v X ≤ a/(2*D)*partnerIntensityMax X ∧
      PartnerChosenModulus X (v X) (w X) ∧
      partnerTrimmedEnergy X β (w X) ≤ B*(((w X).totient:ℝ)*X^(3/4:ℝ))*
        exp (-(a*partnerDecayScale X (v X))) := by
    filter_upwards [hw,hEnergy,hv,quantitative_cutoff_log_error scale 1 hscale (by norm_num),
      eventually_gt_atTop (1:ℝ)] with X hw hEnergy hv hLog hx
    have hlog := hLog (v X) hv.1 hv.2
    have hA := hlog.1.trans_le (hlog.2.1.trans hlog.2.2.1)
    have hU := rpow_nonneg (div_nonneg (log_pos hx).le hA.le) (1/3:ℝ)
    have hsmall : v X ≤ partnerIntensityMax X := by
      simpa using hv.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hU)
    exact ⟨hv.1,hv.2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hU),hw.chosen,
      hEnergy (v X) hv.1 hsmall⟩
  refine ⟨partner_prescribed_block_of_trimmed_mean_square id v w β C a B
    hβ₀ (by linarith) hC ha hB tendsto_id hData,
    quantitative_partner_sample_size_limit id v w scale hscale tendsto_id hv hw,?_⟩
  filter_upwards [hData,hv,quantitative_partner_sample_capacity β scale hβ₀ hscale,
    quantitative_grid_good_sources β a B hβ₀ ha hB,partner_modulus_small 1 zero_lt_one,
    partner_modulus_small (β/2) (by positivity),eventually_gt_atTop (1:ℝ),
    quantitative_cutoff_log_error scale 1 hscale (by norm_num)]
    with X hData hv hcap hGood hXw hsmall hx hLog
  have hLog' := hLog (v X) hv.1 hv.2
  have hA := hLog'.1.trans_le (hLog'.2.1.trans hLog'.2.2.1)
  have hU := rpow_nonneg (div_nonneg (log_pos hx).le hA.le) (1/3:ℝ)
  obtain ⟨h₁,h₂,hw,hE⟩ := hData
  have hw' := hw.admissible
  have hXs : (w X:ℝ) ≤ X := by
    simpa only [mul_one,exp_log (zero_lt_one.trans hx)] using hXw (v X) h₁ (w X) hw'
  have hb : v X ≤ (a/2)*partnerIntensityMax X := hv.2.trans (mul_le_mul_of_nonneg_right hs' hU)
  have hP := (hGood (v X) h₁ hb (w X) hw'.1 hXs (hsmall (v X) h₁ (w X) hw') hE).1
  have hcK : (K X)^2 ≤ (partnerProgressionPool X β (w X)).card := hcap (v X) hv.1 hv.2 (w X) hw'
  have hKK : K X ≤ (K X)^2 := by
    rw [pow_two]
    by_cases hz : K X = 0
    · simp [hz]
    · exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hz)
  exact ⟨Nat.cast_pos.mp hP, powersetCard_nonempty.mpr (hKK.trans hcK)⟩

/-- Equation (3.3) and its sample-size coefficient from uniform energy. -/
theorem three_quarter_partner_law_of_all_moduli_energy {β a B : ℝ}
    (hβ : 37/100 < β) (hβ' : β < 3/4) (ha : 0 < a) (hB : 0 ≤ B)
    (hEnergy : QuantitativeAllModuliEnergy β a B) (C : ℝ) (hC : 1 ≤ C) :
    ∃ scale : ℝ, 0 < scale ∧ ∀ v : ℝ → ℝ,
      (∀ᶠ X : ℝ in atTop, 1 ≤ v X ∧ v X ≤ scale*partnerIntensityMax X) →
      let w (X : ℝ) := quantitativeSelectedModulus X (v X)
      let K (X : ℝ) := ⌈v X / partnerBaseRate (log X) (w X)⌉₊
      (∀ z : ℝ, 0 < z → Tendsto (fun X =>
        partnerFailure (partnerBlock X) (partnerProgressionPool X β (w X)) (K X) C (v X) z)
        atTop (𝓝 0)) ∧
      Tendsto (fun X => (K X:ℝ)*quantitativeBudgetNormalizer X (v X))
        atTop (𝓝 (exp (-eulerMascheroniConstant))) ∧
      (∀ᶠ X : ℝ in atTop, 0 < (partnerBlock X).card ∧
        ((partnerProgressionPool X β (w X)).powersetCard (K X)).Nonempty) :=
  three_quarter_partner_law_of_selected_energy hβ hβ' ha hB hEnergy.selected C hC

end PrimeShifts
