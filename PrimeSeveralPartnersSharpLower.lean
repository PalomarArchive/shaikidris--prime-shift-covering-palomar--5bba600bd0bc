module
public import PrimeSeveralPartnersSharpEndpoint
public import PrimeUniformResidueGRH
public import PrimeRHBlockMass

@[expose] public section

/-! # The sharp lower coefficient in (1.2) -/

namespace PrimeShifts

open Filter Finset Real Asymptotics
open scoped Topology

/-- The manuscript's Dirichlet-GRH coefficient for every admissible
radius and every integer-valued partner rank. -/
theorem severalPartner_sharp_lower_grh (hg : DirichletGRH) {θ c b : ℝ}
    (hθ : 1/2 < θ) (hθ₁ : θ ≤ 1) (hc : 0 < c) (hb : 0 < b)
    (hb₁ : b < (θ-1/2)*c/(2*exp eulerMascheroniConstant))
    (D : ℝ → ℝ) (t : ℝ → ℕ) (hD : ∀ᶠ X : ℝ in atTop, D X ≤ X^θ)
    (ht : ∀ᶠ X : ℝ in atTop, 1 ≤ t X)
    (hU : Tendsto (fun X : ℝ => D X/((t X : ℝ)*log X)) atTop atTop) :
    ∀ᶠ X : ℝ in atTop, ∀ H : Finset ℤ, AdmissibleShifts (D X) H →
      c * ((primesInBlock X (X^θ)).card : ℝ) ≤ (externalSeveralPartnerSources X (X^θ) H (t X)).card →
      b * (((t X : ℝ)*log X)/log (log (D X/((t X : ℝ)*log X)))) ≤ (H.card : ℝ) :=
  let ho := ordinaryChebyshevSqrtEstimate_grh hg
  severalPartner_sharp_lower_of_endpoint hθ hθ₁ hc hb hb₁
    (real_endpoint_residue_error_of_primitive (completeWeighted_of_grh_ordinary hg ho))
    (power_block_normalized_count_of_ordinary ho hθ hθ₁) D t hD ht hU

/-- Weakening the GRH estimate to the two exponents in the manuscript's
unconditional statement. The critical-line application removes `hg`. -/
theorem severalPartner_sharp_piecewise_lower_grh (hg : DirichletGRH) {θ c b : ℝ}
    (hθ : 7/12 < θ) (hθ₁ : θ ≤ 1) (hc : 0 < c) (hb : 0 < b)
    (hb₁ : b < (if 3/5 < θ then θ-1/2 else θ-11/20)*c/(2*exp eulerMascheroniConstant))
    (D : ℝ → ℝ) (t : ℝ → ℕ) (hD : ∀ᶠ X : ℝ in atTop, D X ≤ X^θ)
    (ht : ∀ᶠ X : ℝ in atTop, 1 ≤ t X)
    (hU : Tendsto (fun X : ℝ => D X/((t X : ℝ)*log X)) atTop atTop) :
    ∀ᶠ X : ℝ in atTop, ∀ H : Finset ℤ, AdmissibleShifts (D X) H →
      c * ((primesInBlock X (X^θ)).card : ℝ) ≤ (externalSeveralPartnerSources X (X^θ) H (t X)).card →
        b * (((t X : ℝ)*log X)/log (log (D X/((t X : ℝ)*log X)))) ≤ (H.card : ℝ) := by
  have hExp := severalPartner_piecewiseExponent_le (θ := θ)
  have hden : 0 ≤ (2 : ℝ)*exp eulerMascheroniConstant := mul_nonneg (by norm_num) (exp_pos _).le
  have hcoef := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hExp hc.le) hden
  have hhalf := (by norm_num : (1/2 : ℝ) < 7/12).trans hθ
  exact severalPartner_sharp_lower_grh hg hhalf hθ₁ hc hb (hb₁.trans_le hcoef) D t hD ht hU

end PrimeShifts
