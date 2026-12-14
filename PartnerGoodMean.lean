module
public import PartnerBinomialRelative
public import PartnerOneDrawConcentration
@[expose] public section

/-!
# Relative means from good-source one-draw frequencies

The discarded set may contribute entirely to a single cell. Its cost
is charged against the smallest Poisson target in the frequency range.
-/

namespace PrimeShifts
open Finset Real

noncomputable def partnerRate (P s : Finset ℕ) (p : ℕ) : ℝ :=
  (partnerHits P s p).card / (s.card:ℝ)

noncomputable def partnerMass (k j : ℕ) (r : ℝ) :=
  (k.choose j:ℝ) * (r^j * (1-r)^(k-j))

noncomputable def partnerGoodMean (P A s : Finset ℕ) (k j : ℕ) : ℝ :=
  ∑ p ∈ A, partnerMass k j (partnerRate P s p)

theorem partnerMean_exact (P A s : Finset ℕ) (k j : ℕ) (hs : 0 < s.card) (hj : j ≤ k) :
    ∑ p ∈ A, ((partnerDrawEvent P s k j p).card:ℝ) =
      (s.card:ℝ)^k * partnerGoodMean P A s k j := by
  unfold partnerGoodMean
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  have hc : (partnerHits P s p).card ≤ s.card := by
    simpa using card_le_card (subset_univ (partnerHits P s p))
  have hm : 0 < (s.card:ℝ) := by exact_mod_cast hs
  rw [partnerDrawEvent_binomial, partnerBinomialCount, partnerMass, partnerRate]
  push_cast [Nat.cast_sub hc]
  have he : 1 - ((partnerHits P s p).card:ℝ) / s.card =
      ((s.card:ℝ)-(partnerHits P s p).card)/s.card := by field_simp
  have hp : (s.card:ℝ)^k = (s.card:ℝ)^j * (s.card:ℝ)^(k-j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  rw [he, hp, div_pow, div_pow]
  field_simp

private theorem partner_discard_bound (P A : Finset ℕ) (f : ℕ → ℝ)
    (m τ d t : ℝ) (hA : A ⊆ P) (hm : 0 ≤ m) (hm' : m ≤ 1) (ht : m ≤ t)
    (hτ : 0 ≤ τ) (hd : 0 ≤ d)
    (hbad : ((P \ A).card:ℝ) ≤ τ * (P.card*m))
    (hf : ∀ p ∈ A, |f p - t| ≤ 2*d*t) :
    ((P \ A).card:ℝ) + |∑ p ∈ A, f p - (P.card:ℝ)*t| ≤
      2*(τ+d)*((P.card:ℝ)*t) := by
  have ht0 := hm.trans ht
  have h1 : ((P \ A).card:ℝ) ≤ τ*(P.card*t) :=
    hbad.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) hτ)
  have h2 : ((P \ A).card:ℝ)*t ≤ τ*(P.card*t) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hbad.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hm') hτ)) ht0
  have h3 : |(∑ p ∈ A, f p) - (A.card:ℝ)*t| ≤ (P.card:ℝ)*(2*d*t) := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hf).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hA)) (by positivity)
  have h4 : ((P \ A).card:ℝ) + A.card = P.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hA
  have h5 := congrArg (fun x : ℝ => x*t) h4
  rw [add_comm, ← le_sub_iff_add_le]
  apply abs_le.mpr
  constructor
  · linarith only [h1,h2,(abs_le.mp h3).1,h5]
  · linarith only [h1,h2,(abs_le.mp h3).2,h5,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (P \ A).card) ht0]

theorem partnerGoodMean_close (P A s : Finset ℕ) (k j : ℕ) (C v u η τ : ℝ)
    (hA : A ⊆ P) (hk : 0 < (k:ℝ)) (hj : j ≤ k) (hj' : (j:ℝ) ≤ C*v)
    (hC : 1 ≤ C) (hv : 0 < v) (hu : u ≤ 1) (hη : 0 ≤ η) (hτ : 0 ≤ τ)
    (hd : partnerMeanLoss k (C*v) v u η ≤ 1/2) (hu0 : 0 ≤ u)
    (hbad : ((P \ A).card:ℝ) ≤ τ * ((P.card:ℝ) * exp (-((1+C*log C)*v))))
    (hhit : ∀ p ∈ A, partnerRate P s p ≤ u ∧ |k*partnerRate P s p-v| ≤ η*v) :
    ((P \ A).card:ℝ) + |partnerGoodMean P A s k j - poissonTarget P.card v j| ≤
      2*(τ+partnerMeanLoss k (C*v) v u η) * poissonTarget P.card v j := by
  have hc : 0 ≤ C := by linarith
  have hm : exp (-((1+C*log C)*v)) ≤ 1 := exp_le_one_iff.mpr
    (neg_nonpos.mpr (by have := log_nonneg hC; positivity))
  have ht := poissonTarget_lower 1 j C v hC hv hj'
  simp only [poissonTarget, Nat.cast_one, one_mul] at ht
  refine partner_discard_bound P A _ _ τ _ _ hA (exp_pos _).le hm ht hτ
    (by unfold partnerMeanLoss; positivity) hbad ?_
  intro p hp
  exact (binomial_poisson_relative k j (partnerRate P s p) (C*v) v u η hk hj hj'
    (by unfold partnerRate; positivity) (hhit p hp).1 hu hv.le hη (hhit p hp).2).abs_le_target hd

end PrimeShifts
