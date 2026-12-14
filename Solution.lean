module
public import PrimeRegisteredTheoremOne
public import PrimeMainBundleRH
public import Main

@[expose] public section

namespace PrimeShifts
open Finset Filter Real
open scoped Topology

theorem theorem_1_fixed_fraction_and_several_partner_covers :
    (∀ θ c : ℝ, 1 / 2 < θ → θ ≤ 1 → 0 < c → c < 1 →
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ ∀ D : ℝ → ℝ,
        (∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ) → Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop →
        ∀ᶠ X : ℝ in atTop,
          let P := primesInBlock X (X ^ θ)
          let scale := Real.log X / Real.log (Real.log (D X / Real.log X))
          0 < P.card ∧ 0 < Real.log (Real.log (D X / Real.log X)) ∧ 0 < scale ∧
          (∀ H : Finset ℤ, AdmissibleShifts (D X) H → c * (P.card : ℝ) ≤ ((coveredPrimes X (X ^ θ) H).card : ℝ) → C₁ * scale ≤ (H.card : ℝ)) ∧
          (∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧ c * (P.card : ℝ) ≤ ((coveredPrimesInBlock X (X ^ θ) H).card : ℝ) ∧ (H.card : ℝ) ≤ C₂ * scale)) ∧
    (∀ (θ c η : ℝ) (D : ℝ → ℝ), 1 / 2 < θ → θ ≤ 1 → 0 < c → c < 1 → 0 < η →
      (∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ) → Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop →
      ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
        c * ((primesInBlock X (X ^ θ)).card : ℝ) ≤ (coveredPrimesInBlock X (X ^ θ) H).card ∧
        (H.card : ℝ) ≤ (Real.exp (-Real.eulerMascheroniConstant) * signedPhi c + η) * Real.log X / Real.log (Real.log (D X / Real.log X))) ∧
    (∀ (θ c η : ℝ) (D : ℝ → ℝ), 1 / 2 < θ → θ ≤ 1 → 0 ≤ c → c < 1 → 0 < η →
      (∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ) → Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop →
      ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ, (AdmissibleShifts (D X) H ∧ ∀ j ∈ H, 0 < j) ∧
        c * ((primesInBlock X (X ^ θ)).card : ℝ) ≤ (coveredPrimesInBlock X (X ^ θ) H).card ∧
        (H.card : ℝ) ≤ (Real.exp (-eulerMascheroniConstant) * c / (1 - c) + η) * Real.log X / Real.log (Real.log (D X / Real.log X))) ∧
    (∀ θ c : ℝ, 1 / 2 < θ → θ ≤ 1 → 0 < c → c < 1 →
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ ∀ (D : ℝ → ℝ) (t : ℝ → ℕ),
        (∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ) → (∀ᶠ X : ℝ in atTop, 1 ≤ t X) →
        Tendsto (fun X : ℝ => D X / ((t X : ℝ) * log X)) atTop atTop →
        ∀ᶠ X : ℝ in atTop,
          let Y := X ^ θ; let scale := ((t X : ℝ) * log X) / log (log (D X / ((t X : ℝ) * log X)))
          (∀ H : Finset ℤ, AdmissibleShifts (D X) H → c * ((primesInBlock X Y).card : ℝ) ≤ (externalSeveralPartnerSources X Y H (t X)).card → C₁ * scale ≤ (H.card : ℝ)) ∧
          (∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧ c * ((primesInBlock X Y).card : ℝ) ≤ (internalSeveralPartnerSources X Y H (t X)).card ∧ (H.card : ℝ) ≤ C₂ * scale)) ∧
    (∀ (θ : ℝ) (D : ℝ → ℝ) (t : ℝ → ℕ), 1 / 2 < θ → θ ≤ 1 →
      (∀ᶠ X : ℝ in atTop, 0 ≤ D X) → (∀ᶠ X : ℝ in atTop, 1 ≤ t X) →
      Tendsto (fun X : ℝ => D X / ((t X : ℝ) * log X)) atTop (𝓝 0) →
      Tendsto (fun X : ℝ => ((externalSeveralPartnerSources X (X ^ θ) (fullSeveralPartnerShiftList (D X)) (t X)).card : ℝ) / (primesInBlock X (X ^ θ)).card) atTop (𝓝 0)) ∧
    (∀ (θ c b : ℝ) (D : ℝ → ℝ) (t : ℝ → ℕ), 1 / 2 < θ → θ ≤ 1 → 0 < c → 0 < b →
      b < (θ - 1 / 2) * c / (2 * exp eulerMascheroniConstant) →
      (∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ) → (∀ᶠ X : ℝ in atTop, 1 ≤ t X) →
      Tendsto (fun X : ℝ => D X / ((t X : ℝ) * log X)) atTop atTop →
      ∀ᶠ X : ℝ in atTop, ∀ H : Finset ℤ, AdmissibleShifts (D X) H →
        c * ((primesInBlock X (X ^ θ)).card : ℝ) ≤ (externalSeveralPartnerSources X (X ^ θ) H (t X)).card →
        b * (((t X : ℝ) * log X) / log (log (D X / ((t X : ℝ) * log X)))) ≤ (H.card : ℝ)) ∧
    (∀ (θ c b : ℝ) (D : ℝ → ℝ) (t : ℝ → ℕ), 7 / 12 < θ → θ ≤ 1 → 0 < c → 0 < b →
      b < (if 3 / 5 < θ then θ - 1 / 2 else θ - 11 / 20) * c / (2 * exp eulerMascheroniConstant) →
      (∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ) → (∀ᶠ X : ℝ in atTop, 1 ≤ t X) →
      Tendsto (fun X : ℝ => D X / ((t X : ℝ) * log X)) atTop atTop →
      ∀ᶠ X : ℝ in atTop, ∀ H : Finset ℤ, AdmissibleShifts (D X) H →
        c * ((primesInBlock X (X ^ θ)).card : ℝ) ≤ (externalSeveralPartnerSources X (X ^ θ) H (t X)).card →
        b * (((t X : ℝ) * log X) / log (log (D X / ((t X : ℝ) * log X)))) ≤ (H.card : ℝ)) :=
  theorem_1_fixed_fraction_and_several_partner_covers_rh riemannHypothesis LFunction_eq_zero_re

theorem theorem_3_adaptive_obstruction_and_density_one :
    (∀ θ C : ℝ, 7 / 12 < θ → θ ≤ 1 → 0 ≤ C →
      ∃ δ : ℝ, 0 < δ ∧ ∀ D : ℝ → ℝ,
        Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop → (∀ᶠ X : ℝ in atTop, D X ≤ X) →
        ∀ᶠ X : ℝ in atTop, ∀ H : Finset ℤ, AdmissibleShifts (D X) H →
          H.card ≤ ⌊C * Real.log X / Real.log (Real.log (D X / Real.log X))⌋₊ →
          δ * ((primesInBlock X (X ^ θ)).card : ℝ) ≤ (compositeTargetSources (primesInBlock X (X ^ θ)) H).card) ∧
    (∀ θ M : ℝ, 7 / 12 < θ → θ ≤ 1 → 0 < M →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∀ D : ℝ, 1 ≤ D → D / Real.log X ≤ M →
        ∀ H : Finset ℤ, AdmissibleShifts D H → δ ≤ externalMissFraction X (X ^ θ) H) ∧
    (∀ (θ : ℝ) (D B : ℝ → ℝ), 7 / 12 < θ → θ ≤ 1 →
      (∀ᶠ X : ℝ in atTop, 1 ≤ D X) → (∀ᶠ X : ℝ in atTop, D X ≤ X) →
      ((∃ H : ℝ → Finset ℤ, (∀ᶠ X : ℝ in atTop, AdmissibleShifts (D X) (H X) ∧ ((H X).card : ℝ) ≤ B X) ∧
          Tendsto (fun X : ℝ => externalMissFraction X (X ^ θ) (H X)) atTop (𝓝 0)) ↔
        Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop ∧
          Tendsto (fun X : ℝ => B X * Real.log (Real.log (D X / Real.log X)) / Real.log X) atTop atTop) ∧
      ((∃ H : ℝ → Finset ℤ, (∀ᶠ X : ℝ in atTop, AdmissibleShifts (D X) (H X) ∧ (∀ j ∈ H X, 0 < j) ∧ ((H X).card : ℝ) ≤ B X) ∧
          Tendsto (fun X : ℝ => inBlockMissFraction X (X ^ θ) (H X)) atTop (𝓝 0)) ↔
        Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop ∧
          Tendsto (fun X : ℝ => B X * Real.log (Real.log (D X / Real.log X)) / Real.log X) atTop atTop)) ∧
    (∀ β : ℝ, 37 / 100 < β → β < 3 / 4 →
      ∃ scale : ℝ, 0 < scale ∧ ∀ v : ℝ → ℝ, Tendsto v atTop atTop →
        (∀ᶠ X : ℝ in atTop, v X ≤ scale * partnerIntensityMax X) →
        ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ,
          AdmissibleShifts (⌊X ^ β⌋₊ : ℝ) H ∧ (∀ j ∈ H, 0 < j) ∧
          (H.card : ℝ) ≤ (exp (-eulerMascheroniConstant) + η) * log X * v X / log (log X / v X) ∧
          inBlockMissFraction X (X ^ (3 / 4 : ℝ)) H ≤ exp (-(v X))) ∧
    (∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ,
      AdmissibleShifts (⌊X ^ (3701 / 10000 : ℝ)⌋₊ : ℝ) H ∧ (∀ j ∈ H, 0 < j) ∧
      (H.card : ℝ) ≤ (exp (-eulerMascheroniConstant) + η) * log X ∧
      inBlockMissFraction X (X ^ (3 / 4 : ℝ)) H ≤ 1 / log X) ∧
    (∀ β C ε : ℝ, 37 / 100 < β → β < 3 / 4 → 0 < C → 0 < ε →
      ∀ᶠ X : ℝ in atTop,
        let P := partnerBlock X; let D := Icc 1 ⌊X ^ β⌋₊; let k := ⌊C * log X / log (log X)⌋₊
        (∀ S : ℕ → Finset ℕ, S 0 = ∅ →
          (∀ i < k, ∃ h ∈ D, S (i + 1) = insert h (S i) ∧
            ∀ j ∈ D, ((quantitativeMisses P P (S i)).filter (fun p => p + j ∈ P)).card ≤ ((quantitativeMisses P P (S i)).filter (fun p => p + h ∈ P)).card) →
          inBlockMissFraction X (X ^ (3 / 4 : ℝ)) ((S k).image (fun j : ℕ => (j : ℤ))) ≤ exp (-(exp eulerMascheroniConstant * C)) + ε) ∧
        (∃ S : ℕ → Finset ℕ, S 0 = ∅ ∧
          (∀ i : ℕ, ∃ h ∈ D, S (i + 1) = insert h (S i) ∧
            ∀ j ∈ D, ((quantitativeMisses P P (S i)).filter (fun p => p + j ∈ P)).card ≤ ((quantitativeMisses P P (S i)).filter (fun p => p + h ∈ P)).card) ∧
          S k ⊆ D ∧ (S k).card ≤ k ∧
          inBlockMissFraction X (X ^ (3 / 4 : ℝ)) ((S k).image (fun j : ℕ => (j : ℤ))) ≤ exp (-(exp eulerMascheroniConstant * C)) + ε)) ∧
    (∀ β C ε : ℝ, 0 < β → β ≤ 1 → 0 < C → 0 < ε →
      ∀ᶠ X : ℝ in atTop,
        let Y := X ^ (3 / 4 : ℝ); let D : ℝ := ⌊X ^ β⌋₊; let G := log (log (D / log X))
        ∀ H : Finset ℤ, AdmissibleShifts D H → H.card ≤ ⌊C * log X / G⌋₊ →
          1 - 8 * exp eulerMascheroniConstant * C - ε ≤ ((compositeTargetSources (primesInBlock X Y) H).card : ℝ) / (primesInBlock X Y).card) :=
  theorem_3_adaptive_obstruction_and_density_one_grh LFunction_eq_zero_re

theorem theorem_4_common_list_poisson_partner_law :
    (∀ β C : ℝ, 37 / 100 < β → β < 3 / 4 → 1 ≤ C →
      ∃ scale : ℝ, 0 < scale ∧ ∀ v : ℝ → ℝ,
        (∀ᶠ X : ℝ in atTop, 1 ≤ v X ∧ v X ≤ scale * partnerIntensityMax X) →
        let w (X : ℝ) := quantitativeSelectedModulus X (v X)
        let K (X : ℝ) := ⌈v X / partnerBaseRate (log X) (w X)⌉₊
        (∀ z : ℝ, 0 < z → Tendsto (fun X => partnerFailure (partnerBlock X) (partnerProgressionPool X β (w X)) (K X) C (v X) z) atTop (𝓝 0)) ∧
        Tendsto (fun X => (K X : ℝ) * quantitativeBudgetNormalizer X (v X)) atTop (𝓝 (exp (-eulerMascheroniConstant))) ∧
        (∀ᶠ X : ℝ in atTop, 0 < (partnerBlock X).card ∧ ((partnerProgressionPool X β (w X)).powersetCard (K X)).Nonempty)) ∧
    (∀ (β : ℝ) (v : ℝ → ℝ) (M : ℝ), 37 / 100 < β → β < 3 / 4 →
      (∀ᶠ X : ℝ in atTop, 1 ≤ v X ∧ v X ≤ M) →
      ∀ z : ℝ, 0 < z → Tendsto (fun X => partnerTVFailure (partnerBlock X)
        (partnerProgressionPool X β (quantitativeSelectedModulus X (v X))) (quantitativePartnerSampleSize X (v X)) (v X) z) atTop (𝓝 0)) ∧
    (∀ β : ℝ, 37 / 100 < β → β < 3 / 4 →
      ∃ scale : ℝ, 0 < scale ∧ ∀ v : ℝ → ℝ, Tendsto v atTop atTop →
        (∀ᶠ X : ℝ in atTop, v X ≤ scale * partnerIntensityMax X) →
        ∀ z : ℝ, 0 < z → Tendsto (fun X => partnerTVFailure (partnerBlock X)
          (partnerProgressionPool X β (quantitativeSelectedModulus X (v X))) (quantitativePartnerSampleSize X (v X)) (v X) z) atTop (𝓝 0)) ∧
    Tendsto (fun X : ℝ => (quantitativePartnerSampleSize X (log (log X)) : ℝ) / log X) atTop (𝓝 (exp (-eulerMascheroniConstant))) ∧
    (∀ v : ℝ, 1 ≤ v → Tendsto (fun X : ℝ => (quantitativePartnerSampleSize X v : ℝ) * log (log X) / log X) atTop (𝓝 (exp (-eulerMascheroniConstant) * v))) ∧
    Tendsto (fun X : ℝ => (quantitativePartnerSampleSize X (exp eulerMascheroniConstant) : ℝ) * log (log X) / log X) atTop (𝓝 1) :=
  theorem_4_common_list_poisson_partner_law_grh LFunction_eq_zero_re

end PrimeShifts
