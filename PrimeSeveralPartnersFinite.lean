module
public import PrimeShifts.IntervalResidueBuckets

@[expose] public section

/-! # Finite counts for several prime partners per source -/

namespace PrimeShifts

open Finset

/-- Shifts in the list whose targets are prime, including external targets. -/
def externalPartnerShifts (H : Finset ℤ) (p : ℕ) : Finset ℤ :=
  H.filter fun h => 0 ≤ (p : ℤ) + h ∧ ((p : ℤ) + h).toNat.Prime

/-- Shifts in the list whose targets belong to the given source block. -/
def internalPartnerShifts (P : Finset ℕ) (H : Finset ℤ) (p : ℕ) : Finset ℤ :=
  H.filter fun h => 0 ≤ (p : ℤ) + h ∧ ((p : ℤ) + h).toNat ∈ P

/-- The block primes with at least `t` prime targets at the stated shifts. -/
noncomputable def externalSeveralPartnerSources (X Y : ℝ) (H : Finset ℤ) (t : ℕ) : Finset ℕ :=
  (primesInBlock X Y).filter fun p => t ≤ (externalPartnerShifts H p).card

/-- The block primes with at least `t` targets in the same block. -/
noncomputable def internalSeveralPartnerSources (X Y : ℝ) (H : Finset ℤ) (t : ℕ) : Finset ℕ :=
  let P := primesInBlock X Y
  P.filter fun p => t ≤ (internalPartnerShifts P H p).card

/-- Distinct successful external shifts give distinct prime targets. -/
theorem externalPartnerShifts_card_targets (H : Finset ℤ) (p : ℕ) :
    ((externalPartnerShifts H p).image (fun h => ((p : ℤ) + h).toNat)).card =
      (externalPartnerShifts H p).card := by
  refine card_image_of_injOn ?_
  intro h hh k hk heq
  have hnonneg := (mem_filter.mp hh).2.1
  have knonneg := (mem_filter.mp hk).2.1
  have hcast := congrArg (fun n : ℕ => (n : ℤ)) heq
  simpa only [Int.toNat_of_nonneg hnonneg, Int.toNat_of_nonneg knonneg, add_right_inj] using hcast

/-- Distinct successful internal shifts give distinct in-block targets. -/
theorem internalPartnerShifts_card_targets (P : Finset ℕ) (H : Finset ℤ) (p : ℕ) :
    ((internalPartnerShifts P H p).image (fun h => ((p : ℤ) + h).toNat)).card =
      (internalPartnerShifts P H p).card := by
  refine card_image_of_injOn ?_
  intro h hh k hk heq
  have hnonneg := (mem_filter.mp hh).2.1
  have knonneg := (mem_filter.mp hk).2.1
  have hcast := congrArg (fun n : ℕ => (n : ℤ)) heq
  simpa only [Int.toNat_of_nonneg hnonneg, Int.toNat_of_nonneg knonneg, add_right_inj] using hcast

/-- Counting by source or by signed shift gives the same number of hits. -/
theorem sum_externalPartnerShifts_eq (X Y : ℝ) (H : Finset ℤ) :
    ∑ p ∈ primesInBlock X Y, (externalPartnerShifts H p).card =
      ∑ h ∈ H, (coveredPrimes X Y {h}).card := by
  classical
  simp only [externalPartnerShifts, coveredPrimes, mem_singleton, exists_eq_left, card_filter]
  exact sum_comm

/-- At least `t` ordered hits are charged for each qualifying source. -/
theorem severalPartnerSources_mul_le_hits (X Y : ℝ) (H : Finset ℤ) (t : ℕ) :
    (externalSeveralPartnerSources X Y H t).card * t ≤
      ∑ h ∈ H, (coveredPrimes X Y {h}).card := by
  classical
  rw [← sum_externalPartnerShifts_eq, ← Nat.nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun p hp => (mem_filter.mp hp).2).trans ?_
  exact sum_le_sum_of_subset (filter_subset _ _)

/-- Each internal partner is also counted among the external targets. -/
theorem internalSeveralPartnerSources_subset_external (X Y : ℝ) (H : Finset ℤ) (t : ℕ) :
    internalSeveralPartnerSources X Y H t ⊆ externalSeveralPartnerSources X Y H t := by
  classical
  intro p hp
  obtain ⟨hp, ht⟩ := mem_filter.mp hp
  apply mem_filter.mpr
  refine ⟨hp, ht.trans (card_le_card ?_)⟩
  intro h hh
  obtain ⟨hH, hpos, hq⟩ := mem_filter.mp hh
  exact mem_filter.mpr ⟨hH, hpos, (mem_filter.mp hq).2⟩

/-- For the list of all nonzero multiples of `w` of magnitude below `d`,
at most `t` sources per interval-residue bucket have fewer than `t`
in-block partners. -/
theorem intervalResidueSeveralPartners_missed_le (X Y : ℝ) (a b d : ℤ) (w t : ℕ)
    (hd : 0 < d) (hw : 0 < w) (hab : a ≤ b)
    (hlarge : ∀ p ∈ primesInBlock X Y, w < p)
    (hinterval : ∀ p ∈ primesInBlock X Y, a ≤ (p : ℤ) ∧ (p : ℤ) ≤ b) :
    ((primesInBlock X Y \ internalSeveralPartnerSources X Y
      (intervalResidueShifts d w) t).card : ℤ) ≤
        (b/d - a/d + 1) * (w.totient : ℤ) * (t : ℤ) := by
  classical
  let P := primesInBlock X Y
  let H := intervalResidueShifts d w
  let M := P \ internalSeveralPartnerSources X Y H t
  let B (p : ℕ) := intervalResidueBucket d w p
  have hM : M ⊆ P := sdiff_subset
  have hfiber (z : ℤ × ℤ) : (M.filter fun p => B p = z).card ≤ t := by
    let A := M.filter fun p => B p = z
    by_contra! hbig
    change t < A.card at hbig
    obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < A.card)
    have hmem : p ∈ M := (mem_filter.mp hp).1
    have hBp := (mem_filter.mp hp).2
    have hpartners : (A.erase p).card ≤ (internalPartnerShifts P H p).card := by
      apply card_le_card_of_injOn (fun q : ℕ => (q : ℤ) - p)
      · intro q hq
        obtain ⟨hqp, hqA⟩ := mem_erase.mp hq
        have hqP : q ∈ P := hM (mem_filter.mp hqA).1
        have hBq := (mem_filter.mp hqA).2
        have hqshift : (q : ℤ) - p ∈ H :=
          same_bucket_difference_mem d w p q hd (hBp.trans hBq.symm) (by exact_mod_cast hqp.symm)
        refine mem_filter.mpr ⟨hqshift, ?_⟩
        rw [show (p : ℤ) + ((q : ℤ)-p) = (q : ℤ) by omega]
        simpa only [Int.natCast_nonneg, Int.toNat_natCast, true_and] using hqP
      · intro q _ r _ heq
        have : (q : ℤ) = (r : ℤ) := sub_left_injective heq
        exact_mod_cast this
    have hcount : t ≤ (internalPartnerShifts P H p).card := by
      rw [card_erase_of_mem hp] at hpartners
      omega
    exact (mem_sdiff.mp hmem).2 (mem_filter.mpr ⟨hM hmem, hcount⟩)
  have hcard : M.card ≤ (M.image B).card * t := by
    calc
      _ = ∑ z ∈ M.image B, (M.filter fun p => B p = z).card := card_eq_sum_card_image B M
      _ ≤ ∑ _z ∈ M.image B, t := sum_le_sum fun z _ => hfiber z
      _ = _ := by simp
  let A := M.image (fun p : ℕ => (p : ℤ))
  have hAinterval : ∀ p ∈ A, a ≤ p ∧ p ≤ b := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact hinterval q (hM hq)
  have hwindow := interval_window_card_le A a b d hd hab hAinterval
  have hres : (((A.image (fun p => p % (w : ℤ))).card : ℕ) : ℤ) ≤ (w.totient : ℤ) := by
    exact_mod_cast prime_occupied_residue_card_le M w hw
      (fun p hp => (mem_filter.mp (hM hp)).2) (fun p hp => hlarge p (hM hp))
  have hprod : ((M.image B).card : ℤ) ≤
      ((A.image (fun p => p/d)).card : ℤ) * ((A.image (fun p => p%(w : ℤ))).card : ℤ) := by
    have h := intervalResidueBucket_card_le A d w
    rw [show A.image (intervalResidueBucket d w) = M.image B by
      simp [A, B, image_image, Function.comp_def]] at h
    exact_mod_cast h
  have hB : ((M.image B).card : ℤ) ≤ (b/d-a/d+1) * (w.totient : ℤ) :=
    hprod.trans (mul_le_mul hwindow hres (by positivity) (le_trans (by positivity) hwindow))
  exact (show (M.card : ℤ) ≤ ((M.image B).card : ℤ) * (t : ℤ) by exact_mod_cast hcard).trans
    (mul_le_mul_of_nonneg_right hB (by positivity))

end PrimeShifts
