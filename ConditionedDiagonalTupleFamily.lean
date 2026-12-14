module
public import ConditionedPaperMoment
public import MomentUnionScale
public import MomentIntervalSecond
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- The ordered tuple used by a diagonal moment block. -/
noncomputable def diagonalMomentTuple (j : ℕ) (S : Finset ℤ) : Fin (j+j) → ℤ :=
  if hs : S.card = j then Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs)
  else fun _ => 0

noncomputable def diagonalMomentFamily (J : Finset ℤ) (j : ℕ) : Finset (Fin (j+j) → ℤ) :=
  (J.powersetCard j).image (diagonalMomentTuple j)

theorem diagonalMomentTuple_values (j : ℕ) (S : Finset ℤ) (hs : S.card = j) :
    shiftValues (diagonalMomentTuple j S) = S := by
  classical
  simp only [diagonalMomentTuple, dite_eq_left hs, paired_shiftValues_eq_union S S hs hs, union_self]

theorem diagonalMomentTuple_injOn (J : Finset ℤ) (j : ℕ) :
    Set.InjOn (diagonalMomentTuple j) ↑(J.powersetCard j) := by
  intro S hS T hT heq
  have hs := (Finset.mem_powersetCard.mp hS).2
  have ht := (Finset.mem_powersetCard.mp hT).2
  calc
    S = shiftValues (diagonalMomentTuple j S) := (diagonalMomentTuple_values j S hs).symm
    _ = shiftValues (diagonalMomentTuple j T) := congrArg shiftValues heq
    _ = T := diagonalMomentTuple_values j T ht

theorem diagonalMomentFamily_card_le (J : Finset ℤ) (j : ℕ) :
    (diagonalMomentFamily J j).card ≤ J.card ^ j := by
  classical
  calc
    _ ≤ (J.powersetCard j).card := Finset.card_image_le
    _ = J.card.choose j := Finset.card_powersetCard j J
    _ ≤ J.card ^ j := Nat.choose_le_pow _ _

theorem diagonalMomentFamily_shifts (J : Finset ℤ) (j : ℕ) (D : ℤ)
    (hnz : ∀ x ∈ J, x ≠ 0) (hbound : ∀ x ∈ J, |x| ≤ D) :
    ∀ h ∈ diagonalMomentFamily J j,
      (∀ i, h i ≠ 0) ∧ (∀ i, |h i| ≤ D) ∧ (shiftValues h).card = j := by
  classical
  intro h hh
  obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hh
  obtain ⟨hSJ,hs⟩ := Finset.mem_powersetCard.mp hS
  have heq : diagonalMomentTuple j S = Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs) := by
    simp [diagonalMomentTuple, hs]
  obtain ⟨hn,hb⟩ := appended_subset_shifts_bounded J S S D hs hs hSJ hSJ hnz hbound
  refine ⟨?_, ?_, ?_⟩
  · simpa only [heq] using hn
  · simpa only [heq] using hb
  · rw [diagonalMomentTuple_values j S hs, hs]

#print axioms diagonalMomentFamily_shifts
#print axioms diagonalMomentFamily_card_le
end PrimeShifts
