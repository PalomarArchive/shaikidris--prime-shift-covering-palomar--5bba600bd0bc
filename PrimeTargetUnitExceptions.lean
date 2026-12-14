module
public import PrimeShifts.Definitions
public import Mathlib.Tactic

@[expose] public section
namespace PrimeShifts
open Finset

/-- Source values for which a listed signed shift produces the unit 1. -/
def unitTargetExceptions (P : Finset ℕ) (H : Finset ℤ) : Finset ℕ := by
  classical
  exact P.filter (fun p => ∃ h ∈ H, (p:ℤ)+h = 1)

/-- Each shift can produce 1 from at most one natural source. -/
theorem unit_target_exceptions_card_le (P : Finset ℕ) (H : Finset ℤ) :
    (unitTargetExceptions P H).card ≤ H.card := by
  classical
  have hsub : unitTargetExceptions P H ⊆ H.image (fun h => (1-h).toNat) := by
    intro p hp
    obtain ⟨_,h,hH,he⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_image.mpr
    refine ⟨h,hH,?_⟩
    omega
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Sources whose listed targets all exceed 1 and are nonprime. -/
def compositeTargetSources (P : Finset ℕ) (H : Finset ℤ) : Finset ℕ := by
  classical
  exact P.filter (fun p => ∀ h ∈ H, 1 < (p:ℤ)+h ∧ ¬ ((p:ℤ)+h).toNat.Prime)

/-- For positive shifted targets, replacing nonprime targets by composite
ones discards at most one source per listed shift. -/
theorem missed_count_le_composite_count_add_shifts
    (X Y : ℝ) (H : Finset ℤ)
    (hpositive : ∀ p ∈ primesInBlock X Y, ∀ h ∈ H, 0 < (p:ℤ)+h) :
    ((primesInBlock X Y) \ coveredPrimes X Y H).card ≤
      (compositeTargetSources (primesInBlock X Y) H).card + H.card := by
  classical
  let P := primesInBlock X Y
  let M := P \ coveredPrimes X Y H
  let E := unitTargetExceptions P H
  let G := compositeTargetSources P H
  have hsub : M ⊆ G ∪ E := by
    intro p hp
    have hm := Finset.mem_sdiff.mp hp
    by_cases he : p ∈ E
    · exact Finset.mem_union_right G he
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨hm.1,?_⟩
      intro h hh
      have hpos := hpositive p hm.1 h hh
      have hne : (p:ℤ)+h ≠ 1 := by
        intro heq
        apply he
        exact Finset.mem_filter.mpr ⟨hm.1,h,hh,heq⟩
      have hnprime : ¬ ((p:ℤ)+h).toNat.Prime := by
        intro hp'
        apply hm.2
        exact Finset.mem_filter.mpr ⟨hm.1,h,hh,by omega,hp'⟩
      exact ⟨by omega,hnprime⟩
  calc
    M.card ≤ (G ∪ E).card := Finset.card_le_card hsub
    _ ≤ G.card + E.card := Finset.card_union_le _ _
    _ ≤ G.card + H.card := Nat.add_le_add_left (unit_target_exceptions_card_le P H) _

/-- If the shift radius does not exceed the block start, every shifted
source in the open-left block is positive. -/
theorem block_shifted_targets_positive
    (X Y D : ℝ) (H : Finset ℤ) (hD : D ≤ X)
    (hH : AdmissibleShifts D H) :
    ∀ p ∈ primesInBlock X Y, ∀ h ∈ H, 0 < (p:ℤ)+h := by
  intro p hp h hh
  have hp' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hpcast : ((⌊X⌋₊:ℕ):ℝ)+1 ≤ p := by exact_mod_cast (Nat.succ_le_iff.mpr hp')
  have hX : X < (p:ℝ) := (Nat.lt_floor_add_one X).trans_le hpcast
  have hlow : -D ≤ (h:ℝ) := (abs_le.mp (hH h hh).2).1
  have hs : (0:ℝ) < (p:ℝ)+(h:ℝ) := by linarith
  exact_mod_cast hs

/-- The finite exception bound transfers a missed-fraction lower bound to
a composite-target lower bound once the shift list is small relative to P. -/
theorem composite_target_fraction_of_missed_fraction
    (X Y D δ : ℝ) (H : Finset ℤ) (hD : D ≤ X)
    (hH : AdmissibleShifts D H)
    (hP : (0:ℝ) < (primesInBlock X Y).card)
    (hmiss : δ ≤ (((primesInBlock X Y) \ coveredPrimes X Y H).card:ℝ) / (primesInBlock X Y).card)
    (hsmall : (H.card:ℝ) ≤ (δ/2)*(primesInBlock X Y).card) :
    δ/2 ≤ ((compositeTargetSources (primesInBlock X Y) H).card:ℝ) / (primesInBlock X Y).card := by
  have hc : ((((primesInBlock X Y) \ coveredPrimes X Y H).card:ℕ):ℝ) ≤
      ((compositeTargetSources (primesInBlock X Y) H).card:ℝ) + (H.card:ℝ) := by
    exact_mod_cast missed_count_le_composite_count_add_shifts X Y H (block_shifted_targets_positive X Y D H hD hH)
  have hm := (le_div_iff₀ hP).mp hmiss
  apply (le_div_iff₀ hP).2
  nlinarith

#print axioms composite_target_fraction_of_missed_fraction
#print axioms block_shifted_targets_positive
#print axioms missed_count_le_composite_count_add_shifts
#print axioms unit_target_exceptions_card_le
end PrimeShifts
