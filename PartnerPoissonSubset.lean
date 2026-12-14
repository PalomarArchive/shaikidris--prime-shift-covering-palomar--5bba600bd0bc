module
public import PartnerCommonList
public import PartnerSubsetTransfer

@[expose] public section

/-!
# The partner frequencies of a uniform subset of shifts

The hypotheses concern ordered draws with replacement. The conclusion
uses a single uniformly random subset of distinct shifts. In particular
the conditioning cost is independent of the number of frequencies tested.
-/

namespace PrimeShifts
open Finset

/-- Expected Poisson cell size in a block of N sources. -/
noncomputable def poissonTarget (N : ℕ) (v : ℝ) (i : ℕ) : ℝ :=
  N * (Real.exp (-v) * v^i / i.factorial)

/-- Ordered samples. The count includes multiplicities. -/
def partnerDrawEvent (P s : Finset ℕ) (k i p : ℕ) : Finset (Fin k → ↥s) :=
  univ.filter (fun f => (univ.filter (fun j => p + (f j).val ∈ P)).card = i)

/-- Subset samples. Each shift contributes at most once. -/
def partnerSubsetEvent (P s : Finset ℕ) (k i p : ℕ) : Finset (Finset ℕ) :=
  (s.powersetCard k).filter (fun H => (H.filter (fun h => p + h ∈ P)).card = i)

/-- An ordered sample with full-size image gives exactly the partner
counts of its image, simultaneously for every source. -/
theorem partnerCell_image_eq (P s : Finset ℕ) (k i : ℕ) (f : Fin k → ↥s)
    (h : univ.image (fun j => (f j).val) ∈ s.powersetCard k) :
    partnerCell P (partnerSubsetEvent P s k i) (univ.image (fun j => (f j).val)) =
      partnerCell P (partnerDrawEvent P s k i) f := by
  have hinj : Set.InjOn (fun j => (f j).val) (↑(univ : Finset (Fin k))) :=
    card_image_iff.mp (by simpa using (mem_powersetCard.mp h).2)
  unfold partnerCell
  congr 2
  ext p
  have he : ((univ.image (fun j => (f j).val)).filter (fun u => p + u ∈ P)).card =
      (univ.filter (fun j => p + (f j).val ∈ P)).card := by
    rw [filter_image]
    exact card_image_of_injOn (hinj.mono (by intro j _; exact mem_univ _))
  simp only [mem_filter, partnerSubsetEvent, partnerDrawEvent, h, he, mem_univ, true_and]

/-- A finite failure-probability estimate for (3.3) on the actual subset
space. P can be the prime block and s the pool of positive multiples of w. -/
theorem poisson_partner_subset_bound (P A s : Finset ℕ) (I : Finset ℕ)
    (k : ℕ) (v δ ε : ℝ) (μ : ℕ → ℝ)
    (hA : A ⊆ P) (hP : 0 < P.card) (hs : 0 < s.card) (hk : k^2 ≤ s.card)
    (hv : 0 < v) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hμ : ∀ i ∈ I, ∑ p ∈ A, ((partnerDrawEvent P s k i p).card : ℝ) =
      (s.card:ℝ)^k * μ i)
    (hclose : ∀ i ∈ I, ((P \ A).card : ℝ) + |μ i - poissonTarget P.card v i| ≤
      ε * poissonTarget P.card v i)
    (hpairs : ∀ i ∈ I, ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      (s.card:ℝ)^k * (partnerDrawEvent P s k i p ∩ partnerDrawEvent P s k i q).card ≤
        (1 + δ) * (partnerDrawEvent P s k i p).card * (partnerDrawEvent P s k i q).card) :
    ((partnerBadDraws P (s.powersetCard k) I (partnerSubsetEvent P s k)
        (poissonTarget P.card v) (2*ε)).card : ℝ) / (s.powersetCard k).card ≤
      2 * ((∑ i ∈ I, (μ i + δ * (μ i)^2) / (poissonTarget P.card v i)^2) / ε^2) := by
  classical
  let J := (univ : Finset (Fin k → ↥s))
  let F := partnerBadDraws P (s.powersetCard k) I (partnerSubsetEvent P s k)
    (poissonTarget P.card v) (2*ε)
  let B := partnerBadDraws P J I (partnerDrawEvent P s k)
    (poissonTarget P.card v) (2*ε)
  have hF : F ⊆ s.powersetCard k := filter_subset _ _
  have hB (f : Fin k → ↥s) (hf : (univ.image (fun j => (f j : ℕ))) ∈ F) : f ∈ B := by
    obtain ⟨hh,i,hi,hfail⟩ := mem_filter.mp hf
    refine mem_filter.mpr ⟨mem_univ _,i,hi,?_⟩
    rw [partnerCell_image_eq P s k i f hh] at hfail
    exact hfail
  refine (subset_failure_le_twice s k F B hs hk hF hB).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  have hsize : J.card = s.card ^ k := by
    simp only [J,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  have hj : 0 < J.card := hsize.symm ▸ pow_pos hs k
  have hT (i : ℕ) (_ : i ∈ I) : 0 < poissonTarget P.card v i := by
    have hi := Nat.factorial_pos i
    unfold poissonTarget
    positivity
  exact partnerBadDraws_le P A J I (partnerDrawEvent P s k) (poissonTarget P.card v)
    μ δ ε hA hj hδ hε hT (fun _ _ _ _ => subset_univ _)
    (by rw [hsize,Nat.cast_pow]; exact hμ) hclose (by rw [hsize,Nat.cast_pow]; exact hpairs)

end PrimeShifts
