module
public import PartnerWindowCostGRH
public import PrimeQuantitativeCost
public import PrimeQuantitativeSelectedExamples

@[expose] public section

/-! # The quantitative shift budget and common-list law at the prescribed radius -/

namespace PrimeShifts
open Finset Filter Real
open scoped Topology

/-- For every admissible modulus the signed zero sum and endpoint
remainder fit the trimmed energy budget. -/
theorem all_moduli_energy_grh (hg : DirichletGRH) {β a : ℝ}
    (hβ : 37/100 < β) (hβ' : β < 3/4) (ha : 0 < a) :
    QuantitativeAllModuliEnergy β a 3 := by
  obtain ⟨A,hA,h⟩ := partner_window_cost_grh hg (by linarith : 0 < β) hβ'
  unfold QuantitativeAllModuliEnergy
  filter_upwards [h,quantitative_window_cost_absorb hβ hβ' hA ha] with X he hs v hv _ w hw
  exact (he v hv w hw).trans (hs v hv w hw)

/-- Equation (3.3) along any diverging sequence of block starts, with
the modulus, intensity and rounding chosen before sampling. -/
theorem partner_prescribed_block_full_grh {ι : Type*} {l : Filter ι}
    (hg : DirichletGRH) (X v : ι → ℝ) (w : ι → ℕ) (β C : ℝ)
    (hβ : 37/100 < β) (hβ' : β < 3/4) (hC : 1 ≤ C)
    (hX : Tendsto X l atTop)
    (h : ∀ᶠ i in l, 1 ≤ v i ∧ v i ≤ partnerIntensityMax (X i) ∧
      PartnerChosenModulus (X i) (v i) (w i)) :
    ∀ z : ℝ, 0 < z → Tendsto (fun i =>
      partnerFailure (partnerBlock (X i)) (partnerProgressionPool (X i) β (w i))
        ⌈v i / partnerBaseRate (log (X i)) (w i)⌉₊ C (v i) z) l (𝓝 0) := by
  let a := 2*(1+C*log C)
  have ha : 0 < a := by
    have := log_nonneg hC
    have := zero_lt_one.trans_le hC
    unfold a
    positivity
  apply partner_prescribed_block_of_trimmed_mean_square X v w β C a 3
    (by linarith) (by linarith) hC ha (by norm_num) hX
  have hE := all_moduli_energy_grh hg hβ hβ' ha
  unfold QuantitativeAllModuliEnergy at hE
  filter_upwards [h,hX.eventually hE] with i hi he
  refine ⟨hi.1,?_,hi.2.2,he _ hi.1 hi.2.1 _ hi.2.2.admissible⟩
  rw [show a/(2*(1+C*log C)) = 1 from div_self ha.ne',one_mul]
  exact hi.2.1

/-- Equation (3.2), including the sharp leading coefficient. -/
theorem three_quarter_quantitative_budget_full_grh (hg : DirichletGRH) {β : ℝ}
    (hβ : 37/100 < β) (hβ' : β < 3/4) :
    ∃ scale : ℝ, 0 < scale ∧ ∀ v : ℝ → ℝ, Tendsto v atTop atTop →
      (∀ᶠ X : ℝ in atTop, v X ≤ scale*partnerIntensityMax X) →
      ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ,
        AdmissibleShifts (⌊X^β⌋₊:ℝ) H ∧ (∀ j ∈ H, 0 < j) ∧
        (H.card:ℝ) ≤ (exp (-eulerMascheroniConstant)+η)*log X*v X / log (log X / v X) ∧
        inBlockMissFraction X (X^(3/4:ℝ)) H ≤ exp (-(v X)) :=
  three_quarter_quantitative_budget_of_all_moduli_energy hβ hβ' zero_lt_one (by norm_num : (0:ℝ) ≤ 3)
    (all_moduli_energy_grh hg hβ hβ' zero_lt_one)

/-- Equation (3.3) for the largest permitted primorial, with sample capacity and size. -/
theorem three_quarter_partner_law_full_grh (hg : DirichletGRH) {β : ℝ}
    (hβ : 37/100 < β) (hβ' : β < 3/4) (C : ℝ) (hC : 1 ≤ C) :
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
  three_quarter_partner_law_of_all_moduli_energy hβ hβ' zero_lt_one (by norm_num : (0:ℝ) ≤ 3)
    (all_moduli_energy_grh hg hβ hβ' zero_lt_one) C hC

/-- At radius X^0.3701 the missed fraction can be made at most 1/log X. -/
theorem three_quarter_quantitative_log_log_coverage_grh (hg : DirichletGRH)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ,
      AdmissibleShifts (⌊X^(3701/10000:ℝ)⌋₊:ℝ) H ∧ (∀ j ∈ H, 0 < j) ∧
      (H.card:ℝ) ≤ (exp (-eulerMascheroniConstant)+η)*log X ∧
      inBlockMissFraction X (X^(3/4:ℝ)) H ≤ 1/log X :=
  three_quarter_quantitative_log_log_coverage_of_selected_energy zero_lt_one
    (by norm_num : (0:ℝ) ≤ 3)
    (all_moduli_energy_grh hg (by norm_num : (37/100:ℝ)<3701/10000)
      (by norm_num) zero_lt_one).selected η hη

end PrimeShifts
