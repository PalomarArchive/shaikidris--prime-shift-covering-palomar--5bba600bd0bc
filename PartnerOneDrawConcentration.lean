module
public import PartnerPairLoss
@[expose] public section

/-!
# Common-list concentration using only one-draw data

The pool can be any finite set of positive shifts. For the manuscript it
is the set of multiples of w through H. The only pair input is an upper
bound on the intersection of two sets of successful shifts.
-/

namespace PrimeShifts
open Finset Real

def partnerHits (P s : Finset ℕ) (p : ℕ) : Finset ↥s :=
  univ.filter fun h => p+h.val ∈ P

def partnerBinomialCount (P s : Finset ℕ) (k j p : ℕ) : ℕ :=
  k.choose j * ((partnerHits P s p).card^j * (s.card - (partnerHits P s p).card)^(k-j))

private theorem event_pattern (P s : Finset ℕ) (k j p : ℕ) :
    partnerDrawEvent P s k j p =
      patternCountEvent (fun _ : Fin k => univ) (partnerHits P s p) j := by
  ext f
  simp [partnerDrawEvent, patternCountEvent, partnerPattern, partnerHits]

theorem partnerDrawEvent_binomial (P s : Finset ℕ) (k j p : ℕ) :
    (partnerDrawEvent P s k j p).card = partnerBinomialCount P s k j p := by
  rw [event_pattern, patternCountEvent_binomial, univ_inter]
  have h : (univ \ partnerHits P s p).card = s.card - (partnerHits P s p).card := by
    have he := card_sdiff_add_card_eq_card (subset_univ (partnerHits P s p))
    rw [card_univ, Fintype.card_coe] at he
    omega
  rw [h, partnerBinomialCount]

theorem partnerDrawEvent_pair_le (P s : Finset ℕ) (k j p q : ℕ)
    (J u D : ℝ) (hs : 0 < s.card) (hk : 0 < (k:ℝ))
    (hj : j ≤ k) (hj' : (j:ℝ) ≤ J)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hd : 0 ≤ D)
    (hsmall : partnerPairLoss k J u D ≤ 1/2)
    (hp : ((partnerHits P s p).card:ℝ) ≤ u * s.card)
    (hq : ((partnerHits P s q).card:ℝ) ≤ u * s.card)
    (hover : (s.card:ℝ) * (partnerHits P s p ∩ partnerHits P s q).card ≤
      D * (partnerHits P s p).card * (partnerHits P s q).card) :
    (s.card:ℝ)^k * (partnerDrawEvent P s k j p ∩ partnerDrawEvent P s k j q).card ≤
      (1 + 2 * partnerPairLoss k J u D) * (partnerDrawEvent P s k j p).card *
        (partnerDrawEvent P s k j q).card := by
  rw [event_pattern, event_pattern]
  have hM : 0 < (Fintype.card ↥s:ℝ) := by rw [Fintype.card_coe]; exact_mod_cast hs
  have ha := partner_single_draw_pair (partnerHits P s p) (partnerHits P s q) k j hj
    u D (2 * partnerPairLoss k J u D) hu hu' hd hM
    (by simpa only [Fintype.card_coe] using hp) (by simpa only [Fintype.card_coe] using hq)
    (by simpa only [Fintype.card_coe] using hover) (partner_pair_scale k j J u D hk hj hj' hu hd hsmall)
  rwa [Fintype.card_coe] at ha

/-- Relative simultaneous concentration, including rare cells. The
mean test is a deterministic sum of ordinary binomial counts. -/
theorem poisson_partner_one_draw_bound (P A s : Finset ℕ) (I : Finset ℕ)
    (k : ℕ) (C v u D ε : ℝ) (μ : ℕ → ℝ)
    (hA : A ⊆ P) (hP : 0 < P.card) (hs : 0 < s.card) (hk : k^2 ≤ s.card)
    (hk' : 0 < (k:ℝ)) (hC : 1 ≤ C) (hi : ∀ i ∈ I, (i:ℝ) ≤ C*v)
    (hcv : C*v ≤ k) (hv : 0 < v) (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hd : 0 ≤ D)
    (hsmall : partnerPairLoss k (C*v) u D ≤ 1/2)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hμ : ∀ i ∈ I, ∑ p ∈ A, (partnerBinomialCount P s k i p:ℝ) = (s.card:ℝ)^k * μ i)
    (hclose : ∀ i ∈ I, ((P \ A).card : ℝ) + |μ i - poissonTarget P.card v i| ≤
      ε * poissonTarget P.card v i)
    (hhit : ∀ p ∈ A, ((partnerHits P s p).card:ℝ) ≤ u * s.card)
    (hover : ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      (s.card:ℝ) * (partnerHits P s p ∩ partnerHits P s q).card ≤
        D * (partnerHits P s p).card * (partnerHits P s q).card) :
    ((partnerBadDraws P (s.powersetCard k) I (partnerSubsetEvent P s k)
        (poissonTarget P.card v) (2*ε)).card : ℝ) / (s.powersetCard k).card ≤
      2 * (I.card * (2 / (P.card * exp (-((1+C*log C)*v))) +
        4*(2*partnerPairLoss k (C*v) u D)) / ε^2) := by
  have hc : 0 ≤ C := by linarith
  refine poisson_partner_uniform_bound P A s I k C v _ ε μ hA hP hs hk hC hi hv
    (by unfold partnerPairLoss; positivity) hε hε1 ?_ hclose ?_
  · simpa only [partnerDrawEvent_binomial] using hμ
  · intro i hii p hp q hq hpq
    exact partnerDrawEvent_pair_le P s k i p q (C*v) u D hs hk'
      (Nat.cast_le.mp ((hi i hii).trans hcv)) (hi i hii) hu hu' hd hsmall
      (hhit p hp) (hhit q hq) (hover p hp q hq hpq)

end PrimeShifts
