module
public import PartnerPoissonSubset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-!
# Relative error on the whole Poisson range

The error in the pair bound is charged once per cell. Small Poisson
probabilities enter only through a single lower envelope for the target.
-/

namespace PrimeShifts
open Finset Real

/-- Uniform lower envelope, including the zero-frequency cell. -/
theorem poissonTarget_lower (N i : ℕ) (C v : ℝ) (hC : 1 ≤ C) (hv : 0 < v)
    (hi : (i:ℝ) ≤ C*v) :
    (N:ℝ) * exp (-((1 + C * log C) * v)) ≤ poissonTarget N v i := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hfact : (i.factorial:ℝ) ≤ (C*v)^i := calc
    _ ≤ (i:ℝ)^i := by exact_mod_cast Nat.factorial_le_pow i
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hi i
  have hb : exp ((i:ℝ) * log C) ≤ exp (C*v * log C) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi (log_nonneg hC))
  rw [exp_nat_mul, exp_log hC0] at hb
  rw [mul_pow] at hfact
  have ht := hfact.trans (mul_le_mul_of_nonneg_right hb (pow_nonneg hv.le i))
  have hl : exp (-((1+C*log C)*v)) = exp (-v) / exp (C*v * log C) := by
    rw [← exp_sub]
    congr 1
    ring
  unfold poissonTarget
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [hl, div_le_div_iff₀ (exp_pos _) (by exact_mod_cast Nat.factorial_pos i)]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_left ht (exp_pos (-v)).le

/-- Bounding the relative variance retains a linear inverse-target term. -/
theorem partner_relative_variance_bound (T μ δ ε m : ℝ)
    (hm : 0 < m) (hT : m ≤ T) (hδ : 0 ≤ δ) (hε : ε ≤ 1)
    (hclose : |μ - T| ≤ ε * T) :
    (μ + δ * μ^2) / T^2 ≤ 2 / m + 4 * δ := by
  have ht := hm.trans_le hT
  have hb := hclose.trans (mul_le_of_le_one_left ht.le hε)
  have h0 : 0 ≤ μ := by linarith [(abs_le.mp hb).1]
  have h1 : μ ≤ 2*T := by linarith [(abs_le.mp hb).2]
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) hδ
  calc
    _ ≤ 2 / T + 4 * δ := by
      field_simp
      linarith only [h1,h2]
    _ ≤ _ := add_le_add_left (div_le_div_of_nonneg_left (by norm_num) hm hT) _

/-- A finite bound for the probability of *some* relative error larger
than 2ε, with one choice of the K distinct shifts for the entire block. -/
theorem poisson_partner_uniform_bound (P A s : Finset ℕ) (I : Finset ℕ)
    (k : ℕ) (C v δ ε : ℝ) (μ : ℕ → ℝ)
    (hA : A ⊆ P) (hP : 0 < P.card) (hs : 0 < s.card) (hk : k^2 ≤ s.card)
    (hC : 1 ≤ C) (hi : ∀ i ∈ I, (i:ℝ) ≤ C*v)
    (hv : 0 < v) (hδ : 0 ≤ δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hμ : ∀ i ∈ I, ∑ p ∈ A, ((partnerDrawEvent P s k i p).card : ℝ) =
      (s.card:ℝ)^k * μ i)
    (hclose : ∀ i ∈ I, ((P \ A).card : ℝ) + |μ i - poissonTarget P.card v i| ≤
      ε * poissonTarget P.card v i)
    (hpairs : ∀ i ∈ I, ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      (s.card:ℝ)^k * (partnerDrawEvent P s k i p ∩ partnerDrawEvent P s k i q).card ≤
        (1 + δ) * (partnerDrawEvent P s k i p).card * (partnerDrawEvent P s k i q).card) :
    ((partnerBadDraws P (s.powersetCard k) I (partnerSubsetEvent P s k)
        (poissonTarget P.card v) (2*ε)).card : ℝ) / (s.powersetCard k).card ≤
      2 * (I.card * (2 / (P.card * exp (-((1+C*log C)*v))) + 4*δ) / ε^2) := by
  refine (poisson_partner_subset_bound P A s I k v δ ε μ hA hP hs hk hv hδ hε hμ
    hclose hpairs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi'
  exact partner_relative_variance_bound _ _ _ _ _ (by positivity)
    (poissonTarget_lower _ i C v hC hv (hi i hi')) hδ hε1
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (hclose i hi'))

end PrimeShifts
