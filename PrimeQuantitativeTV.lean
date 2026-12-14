module
public import PrimeQuantitativeTVBasic
public import PrimeSelectedWindowsGRH

@[expose] public section

/-! # Total variation in probability for the actual selected shift pool -/

namespace PrimeShifts

open Finset Filter Real
open scoped Topology

/-- The same finite common-list total variation failure probability. -/
noncomputable abbrev partnerTVFailure := commonListTVFailure

/-- Relative failure dominates total variation failure after allowing for
the Poisson mass outside the retained range. -/
theorem partner_tv_failure_le_relative (P s : Finset ℕ) (K : ℕ) {C v u z : ℝ}
    (hP : 0 < P.card) (hv : 0 < v) (hu : 0 ≤ u)
    (hTail : u + (1-∑ j ∈ partnerFrequencies C v, partnerPoissonMass v j) ≤ z) :
    partnerTVFailure P s K v z ≤ partnerFailure P s K C v u :=
  common_list_tv_failure_le_relative P s K hP hv hu hTail

/-- Total variation convergence in probability for all eventually bounded
admissible intensity families, even if the intensities have no limit. -/
theorem three_quarter_partner_tv_bounded_of_all_moduli_energy {β a B : ℝ}
    (hβ : 37/100 < β) (hβ' : β < 3/4) (ha : 0 < a) (hB : 0 ≤ B)
    (hEnergy : QuantitativeAllModuliEnergy β a B)
    (v : ℝ → ℝ) (M : ℝ) (hv : ∀ᶠ X : ℝ in atTop, 1 ≤ v X ∧ v X ≤ M) :
    ∀ z : ℝ, 0 < z → Tendsto (fun X => partnerTVFailure (partnerBlock X)
      (partnerProgressionPool X β (quantitativeSelectedModulus X (v X)))
      (quantitativePartnerSampleSize X (v X)) (v X) z) atTop (𝓝 0) := by
  apply partner_tv_tendsto_of_relative_all_cutoffs _ _ _ _ (hv.mono (fun _ h => h.1))
  intro C hC
  obtain ⟨scale,hscale,hLaw⟩ := three_quarter_partner_law_of_all_moduli_energy hβ hβ' ha hB hEnergy C hC
  have hU : Tendsto partnerIntensityMax atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ)<1/3 by norm_num)).comp
      (reduced_window_ratio_tendsto.comp tendsto_log_atTop)
  have hRange : ∀ᶠ X : ℝ in atTop, 1 ≤ v X ∧ v X ≤ scale*partnerIntensityMax X := by
    filter_upwards [hv,(hU.const_mul_atTop hscale).eventually_ge_atTop M] with X hx hm
    exact ⟨hx.1,hx.2.trans hm⟩
  obtain ⟨hLaw,_,hP⟩ := hLaw v hRange
  exact ⟨hP.mono (fun _ h => h.1), hLaw⟩

/-- For diverging intensities the fixed cutoff `2v` suffices for every
TV tolerance. Shrinking the allowed cube-root scale for that cutoff
therefore gives total variation in probability. -/
theorem three_quarter_partner_tv_diverging_of_all_moduli_energy {β a B : ℝ}
    (hβ : 37/100 < β) (hβ' : β < 3/4) (ha : 0 < a) (hB : 0 ≤ B)
    (hEnergy : QuantitativeAllModuliEnergy β a B) :
    ∃ scale : ℝ, 0 < scale ∧ ∀ v : ℝ → ℝ, Tendsto v atTop atTop →
      (∀ᶠ X : ℝ in atTop, v X ≤ scale*partnerIntensityMax X) →
      ∀ z : ℝ, 0 < z → Tendsto (fun X => partnerTVFailure (partnerBlock X)
        (partnerProgressionPool X β (quantitativeSelectedModulus X (v X)))
        (quantitativePartnerSampleSize X (v X)) (v X) z) atTop (𝓝 0) := by
  obtain ⟨scale,hscale,hLaw⟩ := three_quarter_partner_law_of_all_moduli_energy hβ hβ' ha hB hEnergy
    2 (by norm_num)
  refine ⟨scale,hscale,?_⟩
  intro v hv hRange
  obtain ⟨hLaw,_,hP⟩ := hLaw v ((hv.eventually_ge_atTop 1).and hRange)
  exact partner_tv_tendsto_of_relative_at_two _ _ _ _ hv (hP.mono (fun _ h => h.1)) hLaw

/-- The bounded-intensity total variation consequence of (3.3) at the
largest primorial. GRH excludes the exceptional-zero deletion window. -/
theorem three_quarter_partner_tv_bounded_grh (hg : DirichletGRH) {β : ℝ}
    (hβ : 37/100 < β) (hβ' : β < 3/4)
    (v : ℝ → ℝ) (M : ℝ) (hv : ∀ᶠ X : ℝ in atTop, 1 ≤ v X ∧ v X ≤ M) :
    ∀ z : ℝ, 0 < z → Tendsto (fun X => partnerTVFailure (partnerBlock X)
      (partnerProgressionPool X β (quantitativeSelectedModulus X (v X)))
      (quantitativePartnerSampleSize X (v X)) (v X) z) atTop (𝓝 0) :=
  three_quarter_partner_tv_bounded_of_all_moduli_energy hβ hβ' zero_lt_one (by norm_num)
    (all_moduli_energy_grh hg hβ hβ' zero_lt_one) v M hv

/-- The diverging-intensity total variation consequence of (3.3), with a
fixed upper scale that works for every positive TV tolerance. -/
theorem three_quarter_partner_tv_diverging_grh (hg : DirichletGRH) {β : ℝ}
    (hβ : 37/100 < β) (hβ' : β < 3/4) :
    ∃ scale : ℝ, 0 < scale ∧ ∀ v : ℝ → ℝ, Tendsto v atTop atTop →
      (∀ᶠ X : ℝ in atTop, v X ≤ scale*partnerIntensityMax X) →
      ∀ z : ℝ, 0 < z → Tendsto (fun X => partnerTVFailure (partnerBlock X)
        (partnerProgressionPool X β (quantitativeSelectedModulus X (v X)))
        (quantitativePartnerSampleSize X (v X)) (v X) z) atTop (𝓝 0) :=
  three_quarter_partner_tv_diverging_of_all_moduli_energy hβ hβ' zero_lt_one (by norm_num)
    (all_moduli_energy_grh hg hβ hβ' zero_lt_one)

end PrimeShifts
