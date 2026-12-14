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
# Shared Challenge definitions for Prime Shifts v2

Consolidates the shared definitions whose elaborated bodies contain abstracted
numeric-literal proof terms (`Nat.AtLeastTwo`) or helper theorems so that
`Challenge.lean` and `Solution.lean` produce byte-identical `ConstantInfo`
entries under `lake comparator`.
-/

@[expose] public section

namespace PrimeShifts
open Finset Filter Real
open scoped Topology

def DirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

def LargestCoverPrimorial (X : ℝ) (w : ℕ) : Prop :=
  (∃ n : ℕ, w = primorial n) ∧ (w : ℝ) ≤ exp (log X / log (log X)) ∧
  ∀ n : ℕ, (primorial n : ℝ) ≤ exp (log X / log (log X)) → primorial n ≤ w

def primeClassPrefix (w n t : ℕ) : ℕ :=
  ((Iic t).filter (fun q : ℕ => q.Prime ∧ (w : ℤ) ∣ (q : ℤ) - n)).card

noncomputable def progressionMain (w : ℕ) (B x : ℝ) : ℝ := (B + ∫ t in (2 : ℝ)..x, 1 / log t) / w.totient

def CompleteProgressionEstimate : Prop :=
  ∃ B C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ w : ℕ, LargestCoverPrimorial X w →
    ∀ n : ℕ, n.Coprime w → ∀ z : ℝ, X ≤ z → z ≤ 2 * X →
      |(primeClassPrefix w n ⌊z⌋₊ : ℝ) - progressionMain w B z| ≤ C * √X * log X

def QuantitativeLargestPrimorial (t : ℝ) (w : ℕ) : Prop :=
  (∃ n : ℕ, w = primorial n) ∧ (w : ℝ) ≤ exp t ∧ ∀ n : ℕ, (primorial n : ℝ) ≤ exp t → primorial n ≤ w

theorem quantitativeLargestPrimorial_exists (t : ℝ) (ht : 0 ≤ t) : ∃ w, QuantitativeLargestPrimorial t w := by
  let S := (Iic ⌊exp t⌋₊).filter (fun n => (primorial n : ℝ) ≤ exp t)
  have hS : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_Iic.mpr (Nat.zero_le _), by simpa using one_le_exp ht⟩⟩
  refine ⟨primorial (S.max' hS), ⟨_, rfl⟩, (mem_filter.mp (S.max'_mem hS)).2, ?_⟩
  intro n hn; exact primorial_mono (S.le_max' n (mem_filter.mpr ⟨mem_Iic.mpr (Nat.le_floor ((Nat.cast_le.mpr le_primorial_self).trans hn)), hn⟩))

noncomputable def partnerEmpiricalMass (P H : Finset ℕ) (j : ℕ) : ℝ :=
  ((P.filter fun p => (H.filter fun h => p + h ∈ P).card = j).card : ℝ) / P.card

noncomputable def partnerPoissonMass (v : ℝ) (j : ℕ) : ℝ := exp (-v) * v ^ j / j.factorial

noncomputable def partnerTotalVariation (P H : Finset ℕ) (v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' j : ℕ, |partnerEmpiricalMass P H j - partnerPoissonMass v j|

end PrimeShifts
