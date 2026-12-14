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
# Covering primes in prescribed blocks by shifts

For each real start `X`, choose a common finite set of nonzero integer shifts
of magnitude at most `D(X)`. A shift covers a source prime `p` in
`(X, X + X^θ]` if `p + h` is prime. An in-block cover also requires the target
to lie in that interval. Several-partner covers count distinct targets per source.

The declarations below give fixed-fraction, complete and density-one covering
results, followed by a Poisson law for the number of partners under one random
list. The first three declarations also appear in `PALOMAR-2026-12-03-000119` v1.
Write `L = log X`, `A = log L`, and let `γ` denote the Euler–Mascheroni constant.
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

/-- **Fixed-fraction order under a short-interval prime-supply hypothesis.** Fix
`1/2 < θ ≤ 1` and `0 < c < 1`. Assume `ShortIntervalPrimeSupply θ`, so the
block has at least `c₀ X^θ / L` primes eventually for some `c₀ > 0`. If
`D(X) ≤ X^θ` eventually and `D(X) / L → ∞`, the minimum number of shifts
covering at least fraction `c` has order `L / log log(D(X) / L)` for all
sufficiently large `X`. The lower bound allows external prime targets and the
upper bound uses in-block targets. The order constants are uniform over `D`. -/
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

/-- **Unconditional dyadic fixed-fraction order.** Fix `0 < c < 1`. On `(X, 2X]`,
the prime number theorem supplies the prime count. If `D(X) ≤ X` eventually
and `D(X) / L → ∞`, the minimum number of shifts covering at least fraction
`c` has order `L / log log(D(X) / L)` for all sufficiently large `X`. The
lower bound allows external prime targets and the upper bound uses in-block
targets. The order constants depend only on `c`. -/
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

/-- **Explicit in-block partial-cover upper bound.** Fix `0 < θ ≤ 1`, `0 ≤ c < 1`
and `λ > 0`. Assume that for every `0 < λ₀ < λ` the block contains at least
`λ₀ X^θ / L` primes for all sufficiently large `X`. If `D(X) ≤ X^θ`
eventually and `D(X) / L → ∞`, then for every fixed `η > 0` there is, on each
sufficiently large block, an admissible shift set covering at least fraction
`c` with in-block targets and at most
`(exp(-γ) c / (λ(1 - c)) + η) L / log log(D(X) / L)` shifts. -/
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

/-- **Theorem 1. Fixed-fraction and several-partner covers.** Fix `1/2 < θ ≤ 1`
and `0 < c < 1`. If `D(X) ≤ X^θ` eventually and `D(X) / L → ∞`, the minimum
shift count for fraction `c` has order `L / log log(D(X) / L)`. The lower
bound allows external targets and the upper bound uses in-block targets. In
this radius regime the explicit in-block upper coefficients are
`exp(-γ) Φ(c)` for signed shifts and `exp(-γ) c / (1 - c)` for positive shifts,
in each case plus any fixed `η > 0`. Here `Φ(c) = -log(1 - c)` up to
`c = 1 - exp(-1)` and `Φ(c) = exp(-1) / (1 - c)` above that threshold. The
positive bound also allows `c = 0`.

If `D(X) ≤ X^θ` and `t(X) ≥ 1` eventually and `D(X) / (t(X) L) → ∞`,
requiring at least `t(X)` distinct targets per covered source gives order
`t(X) L / log log(D(X) / (t(X) L))`, with the same target conventions. Both
order estimates have constants depending only on `θ` and `c`. In the
several-partner regime, every positive coefficient strictly below
`(θ - 1/2)c / (2 exp(γ))` gives an eventual lower bound. For `7/12 < θ ≤ 1`,
the theorem also gives the bound with `s_θ c / (2 exp(γ))` as threshold,
where `s_θ = θ - 1/2` for `θ > 3/5` and `s_θ = θ - 11/20` otherwise.
These lower-coefficient bounds apply to any `c > 0`. If `D(X) ≥ 0` and
`t(X) ≥ 1` eventually and `D(X) / (t(X) L) → 0`, the fraction with `t(X)`
partners tends to zero even using every admissible shift and allowing external
targets. -/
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

/-- **Theorem 2. Complete in-block covers under Dirichlet GRH.** Let `W` be the
largest primorial at most `exp(L / A)` and set `R = ⌈√X L²⌉ W`. The statement
includes existence of `W`, radius bounds giving `R = X^(1/2 + o(1))`, and a
uniform prime-count estimate in reduced classes modulo `W`.

For every fixed `1/2 < θ ≤ 1` and `η > 0`, all sufficiently large blocks
`(X, X + X^θ]` admit a complete in-block cover by at most
`(exp(-γ) + η) L² / A` shifts of magnitude at most `R`. For each fixed
`η > 0`, all sufficiently large `X` and every `R ≤ Y ≤ X` also admit a
cover of `(X, X + Y]` with the same upper bound and radius. This cover sends
every integer in the block coprime to `W` to an in-block prime and covers all
block primes. -/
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

/-- **Theorem 3. Adaptive obstruction and density-one coverage.** For fixed
`7/12 < θ ≤ 1`, write `g = log log(D(X) / L)`. If `D(X) ≤ X` eventually and
`D(X) / L → ∞`, then for each fixed `C ≥ 0`, every admissible signed list of
at most `⌊C L / g⌋` shifts eventually leaves a positive fraction of sources
with all shifted values composite. The fraction has a lower bound depending
only on `θ` and `C`, even for a list chosen after inspecting the block. For
any fixed `M > 0`, a radius `1 ≤ D ≤ ML` leaves a positive missed fraction
even using all shifts and allowing external targets.

Assume `1 ≤ D(X) ≤ X` eventually. The existence of lists of size at most
`B(X)` with missed fraction tending to zero is equivalent to the conjunction
`D(X) / L → ∞` and `B(X) / (L / g) → ∞`. This holds both for signed shifts
allowing external targets and for positive shifts requiring in-block targets.

On `(X, X + X^(3/4)]`, fix `37/100 < β < 3/4`. If `v(X) → ∞` and eventually
`v(X) ≤ λβ (L / A)^(1/3)` for the theorem's positive β-dependent constant,
then for every fixed `η > 0` there is eventually an in-block cover by positive
shifts up to `⌊X^β⌋` with size at most `(exp(-γ) + η) L v(X) / log(L / v(X))`
and missed fraction at most `exp(-v(X))`. At `β = 0.3701` the theorem also
gives missed fraction at most `1 / L` using at most `(exp(-γ) + η)L` shifts.
For fixed `C, ε > 0`, any greedy sequence starting from the empty set and
maximizing new coverage at each step over the same positive shift range
leaves missed fraction at most `exp(-exp(γ) C) + ε` after `⌊C L / A⌋` steps.
Such a sequence exists and its final set has at most that many shifts.

For `0 < β ≤ 1`, `D = ⌊X^β⌋` and fixed `C, ε > 0`, the theorem gives an
explicit lower bound `1 - 8 exp(γ) C - ε` on the fraction whose shifted
targets are all composite for every admissible signed list of size at most
`⌊C L / log log(D / L)⌋`. -/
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

/-- **Theorem 4. Partner counts for one random list.** On `(X, X + X^(3/4)]`
fix `37/100 < β < 3/4`. For intensity `v = v(X)` use the largest primorial
`w` at most `exp(L / (A²(1 + v)))` and draw a uniform `K`-element subset of
the positive multiples of `w` up to `⌊X^β⌋`, with `K = ⌈v L φ(w) / w⌉`.
Every source prime uses this same list. Its count is the number of shifts in
the list taking it to a prime in the block.

For each fixed `C ≥ 1`, if eventually `1 ≤ v(X) ≤ λβC (L / A)^(1/3)` for
the theorem's positive constant depending on `β, C`, the maximum relative
error of the empirical frequencies against `Poisson(v(X))` over integers
`0 ≤ j ≤ C v(X)` tends to zero in probability over the common list. In this
regime the sampling family and the block's prime set are eventually nonempty,
and `K log(L / v(X)) / (L v(X)) → exp(-γ)`.

The total-variation distance to `Poisson(v(X))` tends to zero in probability
over the common list if eventually `1 ≤ v(X) ≤ M` for a fixed `M`, or if
`v(X) → ∞` and eventually `v(X) ≤ λβ (L / A)^(1/3)` for a positive
β-dependent constant. The theorem also gives `K / L → exp(-γ)` at `v = A`
and `K A / L → exp(-γ) v` at each constant `v ≥ 1`, giving limit `1` at
`v = exp(γ)`. -/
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
