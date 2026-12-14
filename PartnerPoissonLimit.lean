module
public import PartnerPoissonUniform

@[expose] public section

/-!
# Relative convergence in probability for the common list

The filter can range jointly over the real start and all allowed values
of the intensity. All source estimates use ordered independent draws,
and the conclusion uses the prescribed uniform subset.
-/

namespace PrimeShifts
open Finset Real Filter
open scoped Topology

/-- Frequencies 0 through floor(Cv), both endpoints included. -/
noncomputable def partnerFrequencies (C v : ℝ) := range (⌊C*v⌋₊ + 1)

/-- The probability of failure anywhere in the indicated frequency range. -/
noncomputable def partnerFailure (P s : Finset ℕ) (k : ℕ) (C v u : ℝ) : ℝ :=
  ((partnerBadDraws P (s.powersetCard k) (partnerFrequencies C v)
    (partnerSubsetEvent P s k) (poissonTarget P.card v) u).card : ℝ) /
    (s.powersetCard k).card

private theorem partnerFailure_anti (P s : Finset ℕ) (k : ℕ) (C v : ℝ)
    {u u' : ℝ} (hu : u ≤ u') :
    partnerFailure P s k C v u' ≤ partnerFailure P s k C v u := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hj
  obtain ⟨hj,i,hi,h⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj,i,hi,hu.trans_lt h⟩

/-- Two ordered-draw bounds suffice. The hypotheses on means include
the discarded sources and the hypotheses on pairs use exact marginals.
Only the number of cells times the relative covariance error has to
vanish. The second limit controls the rarest expected cell. -/
theorem partnerFailure_tendsto_of_pair_bounds {ι : Type*} {l : Filter ι}
    (P s : ι → Finset ℕ) (k : ι → ℕ) (C : ℝ) (v δ : ι → ℝ) (hC : 1 ≤ C)
    (hvalid : ∀ᶠ x in l, 0 < (P x).card ∧ 0 < (s x).card ∧ (k x)^2 ≤ (s x).card ∧
      0 < v x ∧ 0 ≤ δ x)
    (hcov : Tendsto (fun x => ((partnerFrequencies C (v x)).card:ℝ) * δ x) l (𝓝 0))
    (hrare : Tendsto (fun x => ((partnerFrequencies C (v x)).card:ℝ) /
      ((P x).card * exp (-((1 + C * log C) * v x)))) l (𝓝 0))
    (hdist : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, ∃ (A : Finset ℕ) (μ : ℕ → ℝ), A ⊆ P x ∧
      (∀ i ∈ partnerFrequencies C (v x),
        ∑ p ∈ A, ((partnerDrawEvent (P x) (s x) (k x) i p).card : ℝ) =
          ((s x).card:ℝ)^(k x) * μ i) ∧
      (∀ i ∈ partnerFrequencies C (v x), (((P x) \ A).card : ℝ) +
        |μ i - poissonTarget (P x).card (v x) i| ≤ ε * poissonTarget (P x).card (v x) i) ∧
      (∀ i ∈ partnerFrequencies C (v x), ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
        ((s x).card:ℝ)^(k x) * (partnerDrawEvent (P x) (s x) (k x) i p ∩
          partnerDrawEvent (P x) (s x) (k x) i q).card ≤
        (1 + δ x) * (partnerDrawEvent (P x) (s x) (k x) i p).card *
          (partnerDrawEvent (P x) (s x) (k x) i q).card)) :
    ∀ u : ℝ, 0 < u → Tendsto (fun x => partnerFailure (P x) (s x) (k x) C (v x) u)
      l (𝓝 0) := by
  intro u hu
  let ε := min 1 (u/2)
  have hε : 0 < ε := by unfold ε; positivity
  have hεu : 2*ε ≤ u := by linarith only [show ε ≤ u/2 from min_le_right _ _]
  have hlim := (((hrare.const_mul 2).add (hcov.const_mul 4)).div_const (ε^2)).const_mul 2
  simp only [mul_zero, add_zero, zero_div] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun x => by unfold partnerFailure; positivity
  filter_upwards [hvalid, hdist ε hε] with x hx he
  obtain ⟨hp,hs,hk,hv,hδ⟩ := hx
  obtain ⟨A,μ,hA,hμ,hclose,hpairs⟩ := he
  have hi (i : ℕ) (hi : i ∈ partnerFrequencies C (v x)) : (i:ℝ) ≤ C*v x := by
    have hle := Nat.le_of_lt_succ (mem_range.mp hi)
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (mul_nonneg (zero_le_one.trans hC) hv.le))
  refine (partnerFailure_anti (P x) (s x) (k x) C (v x) hεu).trans ?_
  refine (poisson_partner_uniform_bound (P x) A (s x) (partnerFrequencies C (v x))
    (k x) C (v x) (δ x) ε μ hA hp hs hk hC hi hv hδ hε (min_le_left _ _)
    hμ hclose hpairs).trans ?_
  exact le_of_eq (by ring)

end PrimeShifts
