module
public import PrimeSeveralPartnersSharpBudget
public import PrimeSeveralPartnersProgressions

@[expose] public section

/-! # The sharp several-partner coefficient from the two analytic estimates -/

namespace PrimeShifts
open Filter Finset Real
open scoped Topology

/-- Uniform square-root endpoint errors and normalized block mass give
both the sharp one-shift coefficient and the full arbitrary-rank lower bound. -/
theorem severalPartner_sharp_lower_of_endpoint {θ c b : ℝ}
    (hθ : 1/2 < θ) (hθ₁ : θ ≤ 1) (hc : 0 < c) (hb : 0 < b)
    (hb₁ : b < (θ-1/2)*c/(2*exp eulerMascheroniConstant))
    (hEndpoint : ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ T/2 →
      ∀ a : ℕ, a < q → a.Coprime q → ∀ u : ℝ, T/2 ≤ u → u ≤ 2*T →
        |endpointResidue ⌊u⌋₊ q a - u/q.totient| ≤ B*sqrt T*(log T)^2)
    (hMass : Tendsto (fun X : ℝ => ((primesInBlock X (X^θ)).card : ℝ)*log X/X^θ) atTop (𝓝 1))
    (D : ℝ → ℝ) (t : ℝ → ℕ) (hD : ∀ᶠ X : ℝ in atTop, D X ≤ X^θ)
    (ht : ∀ᶠ X : ℝ in atTop, 1 ≤ t X)
    (hU : Tendsto (fun X : ℝ => D X/((t X : ℝ)*log X)) atTop atTop) :
    ∀ᶠ X : ℝ in atTop, ∀ H : Finset ℤ, AdmissibleShifts (D X) H →
      c * ((primesInBlock X (X^θ)).card : ℝ) ≤ (externalSeveralPartnerSources X (X^θ) H (t X)).card →
      b * (((t X : ℝ)*log X)/log (log (D X/((t X : ℝ)*log X)))) ≤ (H.card : ℝ) :=
  severalPartner_sharp_lower_of_hit_bound hθ hθ₁ hc hb hb₁
    (prescribed_oneShift_sharp_upper hθ hθ₁ (prescribed_primeProgressionSaving_of_endpoint hθ hθ₁ hEndpoint))
    hMass D t hD ht hU

/-- The coefficient of the unconditional branch is no larger than the
critical-line coefficient on its entire stated range. -/
theorem severalPartner_piecewiseExponent_le {θ : ℝ} :
    (if 3/5 < θ then θ-1/2 else θ-11/20) ≤ θ-1/2 := by
  split_ifs
  · exact le_rfl
  · exact sub_le_sub_left (by norm_num : (1/2 : ℝ) ≤ 11/20) θ

end PrimeShifts
