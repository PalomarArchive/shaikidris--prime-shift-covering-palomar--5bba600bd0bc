module
public import PrimeQuantitativeRounding
public import PrimeQuantitativeGridSupply
public import PartnerWindowMeanSquare

@[expose] public section

/-! # Selected-modulus transfer of the window estimate -/

namespace PrimeShifts

open Finset Filter Real Asymptotics
open scoped Topology

/-- Uniform clipped-window energy on admissible growing moduli. The
intensity and modulus are both chosen after the block start. -/
def QuantitativeAllModuliEnergy (β a B : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, 1 ≤ v → v ≤ partnerIntensityMax X →
    ∀ w : ℕ, PartnerModulus X v w →
      partnerTrimmedEnergy X β w ≤ B*((w.totient:ℝ)*X^(3/4:ℝ))*
        exp (-(a*partnerDecayScale X v))

/-- The same window estimate restricted to the actual undeleted primorial.
This interface also allows an estimate proved only for the selected modulus. -/
def QuantitativeSelectedEnergy (β a B : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, 1 ≤ v → v ≤ partnerIntensityMax X →
    let w := quantitativeSelectedModulus X v
    partnerTrimmedEnergy X β w ≤ B*((w.totient:ℝ)*X^(3/4:ℝ))*
      exp (-(a*partnerDecayScale X v))

theorem QuantitativeAllModuliEnergy.selected {β a B : ℝ}
    (hEnergy : QuantitativeAllModuliEnergy β a B) : QuantitativeSelectedEnergy β a B := by
  filter_upwards [hEnergy,tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))]
    with X he hL v hv hv'
  exact he v hv hv' _ (quantitativeSelectedModulus_spec hL hv).chosen.admissible

private theorem quantitative_selected_eventually {v : ℝ → ℝ} (hv : ∀ᶠ X in atTop, 1 ≤ v X) :
    ∀ᶠ X : ℝ in atTop, QuantitativeLargestPrimorial (quantitativePrimorialExponent X (v X))
      (quantitativeSelectedModulus X (v X)) := by
  filter_upwards [hv,tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))] with X hv hL
  exact quantitativeSelectedModulus_spec hL hv

/-- Equation (3.2) on the entire manuscript radius range, conditional
only on the selected-modulus grid estimate. The modulus choice and the
sharp normalization of the rounded budget are part of the proof. -/
theorem three_quarter_quantitative_budget_of_selected_energy {β a B : ℝ}
    (hβ : 37/100 < β) (_hβ' : β < 3/4) (ha : 0 < a) (hB : 0 ≤ B)
    (hEnergy : QuantitativeSelectedEnergy β a B) :
    ∃ scale : ℝ, 0 < scale ∧ ∀ v : ℝ → ℝ, Tendsto v atTop atTop →
      (∀ᶠ X : ℝ in atTop, v X ≤ scale*partnerIntensityMax X) →
      ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ,
        AdmissibleShifts (⌊X^β⌋₊:ℝ) H ∧ (∀ j ∈ H, 0 < j) ∧
        (H.card:ℝ) ≤ (exp (-eulerMascheroniConstant)+η)*log X*v X / log (log X / v X) ∧
        inBlockMissFraction X (X^(3/4:ℝ)) H ≤ exp (-(v X)) := by
  let scale := min 1 (a/2)
  have hscale : 0 < scale := lt_min zero_lt_one (by positivity)
  have hβ₀ : 0 < β := by linarith
  refine ⟨scale,hscale,?_⟩
  intro v hvL hvUpper η hη
  let w (X : ℝ) := quantitativeSelectedModulus X (v X)
  have hlow := hvL.eventually_ge_atTop 1
  have hr := hlow.and hvUpper
  have hw : ∀ᶠ X in atTop, QuantitativeLargestPrimorial (quantitativePrimorialExponent X (v X)) (w X) :=
    quantitative_selected_eventually hlow
  have hBudget := quantitative_coverage_budget_limit id v w scale hscale tendsto_id hr hvL hw
  filter_upwards [hEnergy,hw,hr,quantitative_budget_of_grid_energy β a B hβ₀ ha hB,
    (partner_modulus_small 1 zero_lt_one),partner_modulus_small (β/2) (by positivity),
    hBudget.eventually (gt_mem_nhds (show exp (-eulerMascheroniConstant) < exp (-eulerMascheroniConstant)+η by linarith)),
    quantitative_cutoff_log_error scale 1 hscale (by norm_num),eventually_gt_atTop (1:ℝ)]
    with X hE hw hr hgrid hOne hSmall hb hLog hx
  have hw' := hw.chosen.admissible
  have hXw : (w X:ℝ) ≤ X := by
    simpa only [mul_one,exp_log (zero_lt_one.trans hx)] using hOne (v X) hr.1 (w X) hw'
  have hsmall := hSmall (v X) hr.1 (w X) hw'
  have hLog' := hLog (v X) hr.1 hr.2
  have hA : 0 < log (log X) := hLog'.1.trans_le (hLog'.2.1.trans hLog'.2.2.1)
  have hU : 0 ≤ partnerIntensityMax X := rpow_nonneg (div_nonneg (log_pos hx).le hA.le) _
  have hv₁ : v X ≤ partnerIntensityMax X := by
    simpa only [one_mul] using hr.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hU)
  have hv₂ := hr.2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hU)
  have hEE := hE (v X) hr.1 hv₁
  obtain ⟨H,hH,hp,hCard,hMiss⟩ := hgrid (v X) hr.1 hv₂ (w X) hw'.1 hXw hsmall hEE
  refine ⟨H,hH,hp,(Nat.cast_le.mpr hCard).trans ?_,hMiss⟩
  let D := quantitativeLogBudgetScale X (v X)
  let b := (1-2/log X)*partnerBaseRate (log X) (w X)
  let K := ⌈(v X+log 2)/b⌉₊
  have hD : 0 < D := (hLog (v X) hr.1 hr.2).1.trans_le (hLog (v X) hr.1 hr.2).2.1
  have hL := log_pos hx
  have hv₀ := zero_lt_one.trans_le hr.1
  change (K:ℝ)*(D/(log X*v X)) < _ at hb
  change (K:ℝ) ≤ (exp (-eulerMascheroniConstant)+η)*log X*v X/D
  calc
    _ = ((K:ℝ)*(D/(log X*v X)))*(log X*v X/D) := by
      field_simp [hD.ne',hL.ne',hv₀.ne']
    _ ≤ (exp (-eulerMascheroniConstant)+η)*(log X*v X/D) :=
      mul_le_mul_of_nonneg_right hb.le (by positivity)
    _ = _ := by ring

/-- Equation (3.2) from a uniform all-moduli energy estimate. -/
theorem three_quarter_quantitative_budget_of_all_moduli_energy {β a B : ℝ}
    (hβ : 37/100 < β) (hβ' : β < 3/4) (ha : 0 < a) (hB : 0 ≤ B)
    (hEnergy : QuantitativeAllModuliEnergy β a B) :
    ∃ scale : ℝ, 0 < scale ∧ ∀ v : ℝ → ℝ, Tendsto v atTop atTop →
      (∀ᶠ X : ℝ in atTop, v X ≤ scale*partnerIntensityMax X) →
      ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ,
        AdmissibleShifts (⌊X^β⌋₊:ℝ) H ∧ (∀ j ∈ H, 0 < j) ∧
        (H.card:ℝ) ≤ (exp (-eulerMascheroniConstant)+η)*log X*v X / log (log X / v X) ∧
        inBlockMissFraction X (X^(3/4:ℝ)) H ≤ exp (-(v X)) :=
  three_quarter_quantitative_budget_of_selected_energy hβ hβ' ha hB hEnergy.selected

end PrimeShifts
