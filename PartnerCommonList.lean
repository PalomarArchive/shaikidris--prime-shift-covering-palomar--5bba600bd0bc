module
public import PartnerCellConcentration
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# A common list for all partner frequencies

The draw space may be the finite set of all K-element subsets of a pool.
Only the marginal good-source means and a two-source upper bound are used.
-/

namespace PrimeShifts
open Finset Filter
open scoped Topology

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- All cells that are being tested refer to the same list j. -/
noncomputable def partnerBadDraws (P : Finset α) (J : Finset β) (I : Finset ℕ)
    (E : ℕ → α → Finset β) (T : ℕ → ℝ) (u : ℝ) : Finset β := by
  classical
  exact J.filter fun j => ∃ i ∈ I, u < |partnerCell P (E i) j / T i - 1|

/-- Simultaneous bound. The same relative covariance error δ is
allowed for every pair of distinct sources and every cell. -/
theorem partnerBadDraws_le (P A : Finset α) (J : Finset β) (I : Finset ℕ)
    (E : ℕ → α → Finset β) (T μ : ℕ → ℝ) (δ ε : ℝ) (hA : A ⊆ P)
    (hJ : 0 < J.card) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hT : ∀ i ∈ I, 0 < T i)
    (hE : ∀ i ∈ I, ∀ p ∈ A, E i p ⊆ J)
    (hμ : ∀ i ∈ I, ∑ p ∈ A, ((E i p).card : ℝ) = J.card * μ i)
    (hclose : ∀ i ∈ I, ((P \ A).card : ℝ) + |μ i - T i| ≤ ε * T i)
    (hpairs : ∀ i ∈ I, ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      (J.card : ℝ) * (E i p ∩ E i q).card ≤ (1 + δ) * (E i p).card * (E i q).card) :
    ((partnerBadDraws P J I E T (2*ε)).card : ℝ) / J.card ≤
      (∑ i ∈ I, (μ i + δ * (μ i)^2) / (T i)^2) / ε^2 := by
  classical
  let bad (i : ℕ) := J.filter (fun j => 2*ε < |partnerCell P (E i) j / T i - 1|)
  have hsub : partnerBadDraws P J I E T (2*ε) ⊆ I.biUnion bad := by
    intro j hj
    obtain ⟨hj, i, hi, he⟩ := mem_filter.mp hj
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,he⟩⟩
  have hcard : ((partnerBadDraws P J I E T (2*ε)).card : ℝ) ≤
      ∑ i ∈ I, ((bad i).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_biUnion_le)
  have hj : 0 < (J.card : ℝ) := by exact_mod_cast hJ
  refine (div_le_div_of_nonneg_right hcard hj.le).trans ?_
  rw [sum_div, sum_div]
  apply sum_le_sum
  intro i hi
  have ht := hT i hi
  have h := partnerCell_bad_le P A J (E i) (T i) (μ i) δ ε hA ht hδ hε (hE i hi)
    (hμ i hi) (hclose i hi) (hpairs i hi)
  change ((bad i).card : ℝ) * _ ≤ _ at h
  field_simp
  linarith only [h]

end PrimeShifts
