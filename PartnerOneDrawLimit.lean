module
public import PartnerGoodMean
@[expose] public section

/-!
# The relative partner law from one-draw data

All estimates about good sources refer to a single uniform shift from
the finite pool. No distributional estimates about K-tuples or subsets
are assumed. The filter allows v to vary together with the block.
-/

namespace PrimeShifts
open Finset Real Filter
open scoped Topology

structure PartnerPoolBounds (P A s : Finset ℕ) (k : ℕ) (C v u η τ D : ℝ) : Prop where
  good : A ⊆ P
  sources : 0 < P.card
  pool : 0 < s.card
  collision : k^2 ≤ s.card
  size : C*v ≤ k
  intensity : 0 < v
  rate : 0 ≤ u
  sparse : u ≤ 1/4
  error : 0 ≤ η
  discard : 0 ≤ τ
  factor : 0 ≤ D
  bad : ((P \ A).card:ℝ) ≤ τ * ((P.card:ℝ) * exp (-((1+C*log C)*v)))
  hit : ∀ p ∈ A, partnerRate P s p ≤ u ∧ |k*partnerRate P s p-v| ≤ η*v
  overlap : ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
    (s.card:ℝ) * (partnerHits P s p ∩ partnerHits P s q).card ≤
      D * (partnerHits P s p).card * (partnerHits P s q).card

theorem partnerFailure_tendsto_of_single_draw {ι : Type*} {l : Filter ι}
    (P A s : ι → Finset ℕ) (k : ι → ℕ) (C D : ℝ) (v u η τ : ι → ℝ) (hC : 1 ≤ C)
    (hpool : ∀ᶠ x in l, PartnerPoolBounds (P x) (A x) (s x) (k x) C (v x) (u x) (η x) (τ x) D)
    (hmean : Tendsto (fun x => 2*(τ x + partnerMeanLoss (k x) (C*v x) (v x) (u x) (η x))) l (𝓝 0))
    (hcov : Tendsto (fun x => ((partnerFrequencies C (v x)).card:ℝ) *
      (2*partnerPairLoss (k x) (C*v x) (u x) D)) l (𝓝 0))
    (hrare : Tendsto (fun x => ((partnerFrequencies C (v x)).card:ℝ) /
      ((P x).card * exp (-((1 + C * log C) * v x)))) l (𝓝 0)) :
    ∀ z : ℝ, 0 < z → Tendsto (fun x => partnerFailure (P x) (s x) (k x) C (v x) z)
      l (𝓝 0) := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hn (x) (h : PartnerPoolBounds (P x) (A x) (s x) (k x) C (v x) (u x) (η x) (τ x) D) :
      0 ≤ 2*partnerPairLoss (k x) (C*v x) (u x) D := by
    have := h.intensity
    have := h.rate
    have := h.factor
    unfold partnerPairLoss
    positivity
  refine partnerFailure_tendsto_of_pair_bounds P s k C v
    (fun x => 2*partnerPairLoss (k x) (C*v x) (u x) D) hC ?_ hcov hrare ?_
  · filter_upwards [hpool] with x h
    exact ⟨h.sources,h.pool,h.collision,h.intensity,hn x h⟩
  intro ε hε
  filter_upwards [hpool,hmean.eventually (gt_mem_nhds (lt_min hε zero_lt_one)),
    hcov.eventually (gt_mem_nhds zero_lt_one)] with x h he hd
  have hsmall : partnerPairLoss (k x) (C*v x) (u x) D ≤ 1/2 := by
    have hcount : 1 ≤ ((partnerFrequencies C (v x)).card:ℝ) := by
      unfold partnerFrequencies
      rw [card_range]
      exact_mod_cast Nat.succ_pos _
    have hle := le_mul_of_one_le_left (hn x h) hcount
    linarith only [hle,hd]
  have hms : partnerMeanLoss (k x) (C*v x) (v x) (u x) (η x) ≤ 1/2 := by
    linarith only [(lt_min_iff.mp he).2,h.discard]
  have hk := (mul_pos hc h.intensity).trans_le h.size
  have hi (i : ℕ) (hii : i ∈ partnerFrequencies C (v x)) : (i:ℝ) ≤ C*v x := by
    have hle := Nat.le_of_lt_succ (mem_range.mp hii)
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (mul_pos hc h.intensity).le)
  have hj (i : ℕ) (hii : i ∈ partnerFrequencies C (v x)) : i ≤ k x :=
    Nat.cast_le.mp ((hi i hii).trans h.size)
  refine ⟨A x,partnerGoodMean (P x) (A x) (s x) (k x),h.good,?_,?_,?_⟩
  · exact fun i hii => partnerMean_exact _ _ _ _ _ h.pool (hj i hii)
  · intro i hii
    refine (partnerGoodMean_close _ _ _ _ _ _ _ _ _ _ h.good hk (hj i hii)
      (hi i hii) hC h.intensity (h.sparse.trans (by norm_num)) h.error h.discard
      hms h.rate h.bad h.hit).trans ?_
    exact mul_le_mul_of_nonneg_right (lt_min_iff.mp he).1.le
      (by have := h.intensity; unfold poissonTarget; positivity)
  · intro i hii p hp q hq hpq
    have hr (a : ℕ) (ha : a ∈ A x) : ((partnerHits (P x) (s x) a).card:ℝ) ≤ u x * (s x).card :=
      (div_le_iff₀ (show 0 < ((s x).card:ℝ) by exact_mod_cast h.pool)).mp (h.hit a ha).1
    exact partnerDrawEvent_pair_le _ _ _ _ _ _ _ _ _ h.pool hk (hj i hii) (hi i hii)
      h.rate h.sparse h.factor hsmall (hr p hp) (hr q hq) (h.overlap p hp q hq hpq)

end PrimeShifts
