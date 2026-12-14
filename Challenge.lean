module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.Complex.Basic

/-!
# Covering primes in prescribed blocks by shifts: fixed fractions, complete covers, density-one budgets, and random-list Poisson laws

Cumulative v2 Challenge for `PALOMAR-2026-12-03-000119` formalizing Theorems 1–4 of
Idris Ali Shaik, *The minimum number of shifts of size at most `D` covering a fixed proportion
of primes in `(X, X + X^θ]` is of order `log X / log log(D / log X)`*:

- Preserves the three exact registered v1 declarations (`minShiftCover_shortInterval_order`,
  `minShiftCover_dyadic_order`, `minShiftCover_sharp_fraction`).
- Adds the four bundled main theorems (`theorem_1_fixed_fraction_and_several_partner_covers`,
  `theorem_2_complete_cover_grh`, `theorem_3_adaptive_obstruction_and_density_one`, and
  `theorem_4_common_list_poisson_partner_law`).
-/

@[expose] public section

namespace PrimeShifts
open Finset Filter Real
open scoped Topology

/-- The finite set of prime numbers `p` lying in `(X, X + Y]`. -/
noncomputable def primesInBlock (X Y : ℝ) : Finset ℕ := (Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊).filter Nat.Prime
/-- A finite set of signed integer shifts `H ⊂ ℤ` is `D`-admissible if `h ≠ 0` and `|h| ≤ D`. -/
def AdmissibleShifts (D : ℝ) (H : Finset ℤ) : Prop := ∀ h ∈ H, h ≠ 0 ∧ |(h : ℝ)| ≤ D
/-- Primes `p ∈ (X, X + Y]` with some `h ∈ H` such that `p + h` is prime (possibly outside the block). -/
noncomputable def coveredPrimes (X Y : ℝ) (H : Finset ℤ) : Finset ℕ :=
  (primesInBlock X Y).filter fun p => ∃ h ∈ H, 0 ≤ (p : ℤ) + h ∧ ((p : ℤ) + h).toNat.Prime
/-- Primes `p ∈ (X, X + Y]` with some `h ∈ H` such that `p + h ∈ primesInBlock X Y`. -/
noncomputable def coveredPrimesInBlock (X Y : ℝ) (H : Finset ℤ) : Finset ℕ :=
  (primesInBlock X Y).filter fun p => ∃ h ∈ H, ∃ q ∈ primesInBlock X Y, (p : ℤ) + h = (q : ℤ)
/-- Eventual prime-supply lower bound of order `X^θ / log X` on `(X, X + X^θ]`. -/
def ShortIntervalPrimeSupply (θ : ℝ) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ X : ℝ in Filter.atTop, c₀ * (X ^ θ / Real.log X) ≤ ((primesInBlock X (X ^ θ)).card : ℝ)

def compositeTargetSources (P : Finset ℕ) (H : Finset ℤ) : Finset ℕ := by
  classical
  exact P.filter (fun p => ∀ h ∈ H, 1 < (p : ℤ) + h ∧ ¬ ((p : ℤ) + h).toNat.Prime)
noncomputable def inBlockMissFraction (x y : ℝ) (H : Finset ℤ) : ℝ :=
  (((primesInBlock x y) \ coveredPrimesInBlock x y H).card : ℝ) / (primesInBlock x y).card
noncomputable def externalMissFraction (X Y : ℝ) (H : Finset ℤ) : ℝ :=
  (((primesInBlock X Y) \ coveredPrimes X Y H).card : ℝ) / (primesInBlock X Y).card
noncomputable def signedPhi (c : ℝ) : ℝ := if c ≤ 1 - exp (-1) then -log (1 - c) else exp (-1) / (1 - c)
def DirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2
def LargestCoverPrimorial (X : ℝ) (w : ℕ) : Prop :=
  (∃ n : ℕ, w = primorial n) ∧ (w : ℝ) ≤ exp (log X / log (log X)) ∧
  ∀ n : ℕ, (primorial n : ℝ) ≤ exp (log X / log (log X)) → primorial n ≤ w
noncomputable def completeMultiplier (X : ℝ) : ℕ := ⌈√X * (log X) ^ 2⌉₊
def primeClassPrefix (w n t : ℕ) : ℕ :=
  ((Iic t).filter (fun q : ℕ => q.Prime ∧ (w : ℤ) ∣ (q : ℤ) - n)).card
noncomputable def progressionMain (w : ℕ) (B x : ℝ) : ℝ := (B + ∫ t in (2 : ℝ)..x, 1 / log t) / w.totient
def CompleteProgressionEstimate : Prop :=
  ∃ B C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ w : ℕ, LargestCoverPrimorial X w →
    ∀ n : ℕ, n.Coprime w → ∀ z : ℝ, X ≤ z → z ≤ 2 * X →
      |(primeClassPrefix w n ⌊z⌋₊ : ℝ) - progressionMain w B z| ≤ C * √X * log X

def externalPartnerShifts (H : Finset ℤ) (p : ℕ) : Finset ℤ :=
  H.filter fun h => 0 ≤ (p : ℤ) + h ∧ ((p : ℤ) + h).toNat.Prime
def internalPartnerShifts (P : Finset ℕ) (H : Finset ℤ) (p : ℕ) : Finset ℤ :=
  H.filter fun h => 0 ≤ (p : ℤ) + h ∧ ((p : ℤ) + h).toNat ∈ P
noncomputable def externalSeveralPartnerSources (X Y : ℝ) (H : Finset ℤ) (t : ℕ) : Finset ℕ :=
  (primesInBlock X Y).filter fun p => t ≤ (externalPartnerShifts H p).card
noncomputable def internalSeveralPartnerSources (X Y : ℝ) (H : Finset ℤ) (t : ℕ) : Finset ℕ :=
  let P := primesInBlock X Y; P.filter fun p => t ≤ (internalPartnerShifts P H p).card
noncomputable def fullSeveralPartnerShiftList (D : ℝ) : Finset ℤ := (Icc (-((⌊D⌋₊ : ℕ) : ℤ)) (⌊D⌋₊ : ℕ)).erase 0
open scoped Classical in
noncomputable def quantitativeMisses (A P S : Finset ℕ) : Finset ℕ := A.filter fun p => ∀ h ∈ S, p + h ∉ P

noncomputable def partnerCell {α β : Type*} [DecidableEq β] (A : Finset α) (E : α → Finset β) (j : β) : ℝ :=
  ((A.filter (fun p => j ∈ E p)).card : ℝ)
noncomputable def partnerBadDraws {α β : Type*} [DecidableEq β]
    (P : Finset α) (J : Finset β) (I : Finset ℕ) (E : ℕ → α → Finset β) (T : ℕ → ℝ) (u : ℝ) : Finset β := by
  classical
  exact J.filter fun j => ∃ i ∈ I, u < |partnerCell P (E i) j / T i - 1|
noncomputable def poissonTarget (N : ℕ) (v : ℝ) (i : ℕ) : ℝ := N * (Real.exp (-v) * v ^ i / i.factorial)
def partnerSubsetEvent (P s : Finset ℕ) (k i p : ℕ) : Finset (Finset ℕ) :=
  (s.powersetCard k).filter (fun H => (H.filter (fun h => p + h ∈ P)).card = i)
noncomputable def partnerFrequencies (C v : ℝ) := range (⌊C * v⌋₊ + 1)
noncomputable def partnerFailure (P s : Finset ℕ) (k : ℕ) (C v u : ℝ) : ℝ :=
  ((partnerBadDraws P (s.powersetCard k) (partnerFrequencies C v)
    (partnerSubsetEvent P s k) (poissonTarget P.card v) u).card : ℝ) / (s.powersetCard k).card
noncomputable def partnerProgressionPool (X β : ℝ) (w : ℕ) : Finset ℕ := (Icc 1 (⌊X ^ β⌋₊ / w)).image (fun i => i * w)
noncomputable def partnerBaseRate (L : ℝ) (w : ℕ) := (w : ℝ) / w.totient / L
noncomputable def partnerBlock (X : ℝ) := primesInBlock X (X ^ (3 / 4 : ℝ))
noncomputable def partnerIntensityMax (X : ℝ) := (log X / log (log X)) ^ (1 / 3 : ℝ)
def QuantitativeLargestPrimorial (t : ℝ) (w : ℕ) : Prop :=
  (∃ n : ℕ, w = primorial n) ∧ (w : ℝ) ≤ exp t ∧ ∀ n : ℕ, (primorial n : ℝ) ≤ exp t → primorial n ≤ w
theorem quantitativeLargestPrimorial_exists (t : ℝ) (ht : 0 ≤ t) : ∃ w, QuantitativeLargestPrimorial t w := by
  let S := (Iic ⌊exp t⌋₊).filter (fun n => (primorial n : ℝ) ≤ exp t)
  have hS : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_Iic.mpr (Nat.zero_le _), by simpa using one_le_exp ht⟩⟩
  refine ⟨primorial (S.max' hS), ⟨_, rfl⟩, (mem_filter.mp (S.max'_mem hS)).2, ?_⟩
  intro n hn; exact primorial_mono (S.le_max' n (mem_filter.mpr ⟨mem_Iic.mpr (Nat.le_floor ((Nat.cast_le.mpr le_primorial_self).trans hn)), hn⟩))
noncomputable def quantitativePrimorialExponent (X v : ℝ) : ℝ := log X / ((log (log X)) ^ 2 * (1 + v))
noncomputable def quantitativeSelectedModulus (X v : ℝ) : ℕ :=
  if h : 0 ≤ quantitativePrimorialExponent X v then (quantitativeLargestPrimorial_exists _ h).choose else 1
noncomputable def quantitativeLogBudgetScale (X v : ℝ) : ℝ := log (log X / v)
noncomputable def quantitativeBudgetNormalizer (X v : ℝ) : ℝ := quantitativeLogBudgetScale X v / (log X * v)
noncomputable def quantitativePartnerSampleSize (X v : ℝ) : ℕ := ⌈v / partnerBaseRate (log X) (quantitativeSelectedModulus X v)⌉₊
noncomputable def partnerEmpiricalMass (P H : Finset ℕ) (j : ℕ) : ℝ :=
  ((P.filter fun p => (H.filter fun h => p + h ∈ P).card = j).card : ℝ) / P.card
noncomputable def partnerPoissonMass (v : ℝ) (j : ℕ) : ℝ := exp (-v) * v ^ j / j.factorial
noncomputable def partnerTotalVariation (P H : Finset ℕ) (v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' j : ℕ, |partnerEmpiricalMass P H j - partnerPoissonMass v j|
noncomputable def commonListTVFailure (P s : Finset ℕ) (K : ℕ) (v z : ℝ) : ℝ :=
  (((s.powersetCard K).filter fun H => z < partnerTotalVariation P H v).card : ℝ) / (s.powersetCard K).card
noncomputable abbrev partnerTVFailure := commonListTVFailure

/-- **Registered v1 interface (Theorem 1, short-interval order under `ShortIntervalPrimeSupply`).**
Preserved verbatim for compatibility with `PALOMAR-2026-12-03-000119` v1. -/
theorem minShiftCover_shortInterval_order
    (θ c : ℝ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) (hc₀ : 0 < c) (hc₁ : c < 1)
    (hP : ShortIntervalPrimeSupply θ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧
      ∀ D : ℝ → ℝ,
        (∀ᶠ X : ℝ in Filter.atTop, D X ≤ X ^ θ) →
        Filter.Tendsto (fun X : ℝ => D X / Real.log X) Filter.atTop Filter.atTop →
        ∀ᶠ X : ℝ in Filter.atTop,
          let P := primesInBlock X (X ^ θ)
          let scale := Real.log X / Real.log (Real.log (D X / Real.log X))
          0 < P.card ∧ 0 < Real.log (Real.log (D X / Real.log X)) ∧ 0 < scale ∧
          (∀ H : Finset ℤ, AdmissibleShifts (D X) H →
            c * (P.card : ℝ) ≤ ((coveredPrimes X (X ^ θ) H).card : ℝ) → C₁ * scale ≤ (H.card : ℝ)) ∧
          (∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
            c * (P.card : ℝ) ≤ ((coveredPrimesInBlock X (X ^ θ) H).card : ℝ) ∧ (H.card : ℝ) ≤ C₂ * scale) := by sorry

/-- **Registered v1 interface (Theorem 1, unconditional dyadic order).**
Preserved verbatim for compatibility with `PALOMAR-2026-12-03-000119` v1. -/
theorem minShiftCover_dyadic_order
    (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧
      ∀ D : ℝ → ℝ,
        (∀ᶠ X : ℝ in Filter.atTop, D X ≤ X) →
        Filter.Tendsto (fun X : ℝ => D X / Real.log X) Filter.atTop Filter.atTop →
        ∀ᶠ X : ℝ in Filter.atTop,
          let P := primesInBlock X X
          let scale := Real.log X / Real.log (Real.log (D X / Real.log X))
          0 < P.card ∧ 0 < Real.log (Real.log (D X / Real.log X)) ∧ 0 < scale ∧
          (∀ H : Finset ℤ, AdmissibleShifts (D X) H →
            c * (P.card : ℝ) ≤ ((coveredPrimes X X H).card : ℝ) → C₁ * scale ≤ (H.card : ℝ)) ∧
          (∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
            c * (P.card : ℝ) ≤ ((coveredPrimesInBlock X X H).card : ℝ) ∧ (H.card : ℝ) ≤ C₂ * scale) := by sorry

/-- **Registered v1 interface (Theorem 1, explicit partial-cover upper bound).**
Preserved verbatim for compatibility with `PALOMAR-2026-12-03-000119` v1. -/
theorem minShiftCover_sharp_fraction
    (θ c lam η : ℝ) (D : ℝ → ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hc0 : 0 ≤ c) (hc1 : c < 1) (hlam : 0 < lam) (hη : 0 < η)
    (hquant : ∀ lam₀ : ℝ, 0 < lam₀ → lam₀ < lam →
      ∀ᶠ X : ℝ in Filter.atTop, lam₀ * X ^ θ ≤ ((primesInBlock X (X ^ θ)).card : ℝ) * Real.log X)
    (hupper : ∀ᶠ X : ℝ in Filter.atTop, D X ≤ X ^ θ)
    (hD : Filter.Tendsto (fun X : ℝ => D X / Real.log X) Filter.atTop Filter.atTop) :
    ∀ᶠ X : ℝ in Filter.atTop, ∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
      c * ((primesInBlock X (X ^ θ)).card : ℝ) ≤ (coveredPrimesInBlock X (X ^ θ) H).card ∧
      (H.card : ℝ) ≤
        (Real.exp (-Real.eulerMascheroniConstant) * c / (lam * (1 - c)) + η) *
          Real.log X / Real.log (Real.log (D X / Real.log X)) := by sorry

/-- **Theorem 1 (Fixed-fraction and several-partner shift covers on prescribed short blocks).**
Unconditionally for every `1/2 < θ ≤ 1` and `0 < c < 1`:
- Exact covering order `log X / log log(D / log X)` (1.1), signed `e^(-γ) Φ(c)` and positive
  `e^(-γ) c / (1 - c)` in-block upper coefficients.
- Several-partner corollary (1.2): exact order `t log X / log log(D / (t log X))` for varying
  `t(X) ≥ 1`, vanishing fraction when `D / (t log X) → 0`, and sharp lower coefficients
  `(θ - 1/2) c / (2 e^γ)` (`1/2 < θ ≤ 1`) and `s_θ c / (2 e^γ)` (`7/12 < θ ≤ 1`). -/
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
        b * (((t X : ℝ) * log X) / log (log (D X / ((t X : ℝ) * log X)))) ≤ (H.card : ℝ)) := by sorry

/-- **Theorem 2 (Covering every prime in a prescribed short block under Dirichlet GRH).**
Retains the manuscript's explicit `DirichletGRH` premise: existence and radius bounds for
`R = ⌈√X (log X)²⌉ W = X^(1/2+o(1))`, uniform progression estimate, Part (a) complete
in-block prime cover on `(X, X + X^θ]` (`1/2 < θ ≤ 1`), and Part (b) uniform complete cover
sending every integer `n ∈ (X, X + Y]` coprime to `W` to an in-block prime (`R ≤ Y ≤ X`),
each of cardinality at most `(e^(-γ) + η) (log X)² / log log X` (equation (2.1)). -/
theorem theorem_2_complete_cover_grh (hg : DirichletGRH) :
    (∀ X : ℝ, 1 < log X → ∃ w : ℕ, LargestCoverPrimorial X w) ∧
    (∀ (X : ℝ) (w : ℕ), 2 < X → 1 < log X → LargestCoverPrimorial X w →
      X ≤ ((completeMultiplier X * w : ℕ) : ℝ) ^ 2 ∧
      2 * log (4 * ((completeMultiplier X * w : ℕ) + 1 : ℝ)) ≤ log X + 2 * log 16 + 4 * log (log X) + 2 * log X / log (log X)) ∧
    (∀ θ : ℝ, 1 / 2 < θ → ∀ᶠ X : ℝ in atTop, ∀ w : ℕ, LargestCoverPrimorial X w → ((completeMultiplier X * w : ℕ) : ℝ) ≤ X ^ θ) ∧
    CompleteProgressionEstimate ∧
    (∀ (θ η : ℝ), 1 / 2 < θ → θ ≤ 1 → 0 < η →
      ∀ᶠ X : ℝ in atTop, ∀ w : ℕ, LargestCoverPrimorial X w →
        ∃ H : Finset ℤ, AdmissibleShifts ((completeMultiplier X * w : ℕ) : ℝ) H ∧
          (H.card : ℝ) ≤ (exp (-eulerMascheroniConstant) + η) * (log X) ^ 2 / log (log X) ∧
          coveredPrimesInBlock X (X ^ θ) H = primesInBlock X (X ^ θ)) ∧
    (∀ η : ℝ, 0 < η →
      ∀ᶠ X : ℝ in atTop, ∀ w : ℕ, LargestCoverPrimorial X w →
        ∀ Y : ℝ, ((completeMultiplier X * w : ℕ) : ℝ) ≤ Y → Y ≤ X →
          ∃ H : Finset ℤ, AdmissibleShifts ((completeMultiplier X * w : ℕ) : ℝ) H ∧
            (H.card : ℝ) ≤ (exp (-eulerMascheroniConstant) + η) * (log X) ^ 2 / log (log X) ∧
            (∀ n ∈ Ioc ⌊X⌋₊ ⌊X + Y⌋₊, n.Coprime w → ∃ h ∈ H, ∃ q ∈ primesInBlock X Y, (n : ℤ) + h = q) ∧
            coveredPrimesInBlock X Y H = primesInBlock X Y) := by sorry

/-- **Theorem 3 (Adaptive obstruction, necessary and sufficient density-one budget, and quantitative three-quarter bounds).**
For `7/12 < θ ≤ 1`: adaptive composite-target lower bound (3.1), bounded-radius obstruction,
and the exact `D / log X → ∞ ∧ B log log(D / log X) / log X → ∞` density-one equivalence for
both signed external and positive in-block lists. On `(X, X + X^(3/4)]`: quantitative budget
(3.2) for `37/100 < β < 3/4`, explicit `β = 0.3701` / `v = log log X` bound, greedy
fixed-budget bound `exp(-e^γ C) + ε` and existence, and sharp `1 - 8 e^γ C - ε` lower bound. -/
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
          1 - 8 * exp eulerMascheroniConstant * C - ε ≤ ((compositeTargetSources (primesInBlock X Y) H).card : ℝ) / (primesInBlock X Y).card) := by sorry

/-- **Theorem 4 (Uniform relative Poisson partner-count law and total-variation convergence for one common random list).**
On `Y = X^(3/4)` with `37/100 < β < 3/4` and `C ≥ 1`: uniform relative convergence in
probability across `0 ≤ j ≤ C v` for `1 ≤ v ≤ λ_{β,C} (L / A)^(1/3)` (equation (3.3)),
sample-size normalizer limits (including `v = log log X` and `v = e^γ`), and total-variation
convergence to `Poisson(v)` for both bounded and diverging intensities. -/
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
    Tendsto (fun X : ℝ => (quantitativePartnerSampleSize X (exp eulerMascheroniConstant) : ℝ) * log (log X) / log X) atTop (𝓝 1) := by sorry

end PrimeShifts
