module
public import PrimeSeveralPartnersUpper
public import PrimeShiftsRH

@[expose] public section

/-! # The several-partner bounds with prime supply from RH -/

namespace PrimeShifts
open Finset Filter Real
open scoped Topology

theorem severalPartner_order_rh (hRH : RiemannHypothesis) (θ c : ℝ) (hθ : 1/2 < θ) (hθ₁ : θ ≤ 1)
    (hc : 0 < c) (hc₁ : c < 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ ∀ (D : ℝ → ℝ) (t : ℝ → ℕ),
      (∀ᶠ X : ℝ in atTop, D X ≤ X^θ) → (∀ᶠ X : ℝ in atTop, 1 ≤ t X) →
      Tendsto (fun X : ℝ => D X/((t X : ℝ)*log X)) atTop atTop →
      ∀ᶠ X : ℝ in atTop,
        let Y := X^θ
        let scale := ((t X : ℝ)*log X)/log (log (D X/((t X : ℝ)*log X)))
        (∀ H : Finset ℤ, AdmissibleShifts (D X) H →
          c * ((primesInBlock X Y).card : ℝ) ≤ (externalSeveralPartnerSources X Y H (t X)).card →
          C₁ * scale ≤ (H.card : ℝ)) ∧
        (∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
          c * ((primesInBlock X Y).card : ℝ) ≤ (internalSeveralPartnerSources X Y H (t X)).card ∧
          (H.card : ℝ) ≤ C₂ * scale) :=
  severalPartner_order θ c hθ hθ₁ hc hc₁ (short_interval_prime_supply_rh hRH hθ hθ₁)

theorem severalPartner_full_radius_fraction_tendsto_rh (hRH : RiemannHypothesis) (θ : ℝ) (hθ : 1/2 < θ) (hθ₁ : θ ≤ 1) (D : ℝ → ℝ) (t : ℝ → ℕ)
    (hD : ∀ᶠ X : ℝ in atTop, 0 ≤ D X) (ht : ∀ᶠ X : ℝ in atTop, 1 ≤ t X)
    (hsmall : Tendsto (fun X : ℝ => D X / ((t X : ℝ) * log X)) atTop (𝓝 0)) :
    Tendsto (fun X : ℝ =>
      ((externalSeveralPartnerSources X (X^θ) (fullSeveralPartnerShiftList (D X)) (t X)).card : ℝ) /
        (primesInBlock X (X^θ)).card) atTop (𝓝 0) :=
  severalPartner_full_radius_fraction_tendsto θ (by linarith)
    (short_interval_prime_supply_rh hRH hθ hθ₁) D t hD ht hsmall

end PrimeShifts
