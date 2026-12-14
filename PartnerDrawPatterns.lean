module
public import PartnerWeightedPatterns
@[expose] public section

/-!
# Partition ordered draws by their exact set of hits

Conditioning on a first hit pattern allows a different set of admissible
values at every coordinate. The second hit pattern is then counted by a
product, including when either pattern is empty.
-/

namespace PrimeShifts
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}

def partnerPattern (B : Finset α) (f : Fin k → α) :=
  univ.filter fun i => f i ∈ B

def patternCell (A : Fin k → Finset α) (B : Finset α) (I : Finset (Fin k))
    (i : Fin k) : Finset α :=
  if i ∈ I then A i ∩ B else A i \ B

def patternCountEvent (A : Fin k → Finset α) (B : Finset α) (j : ℕ) :=
  (Fintype.piFinset A).filter fun f => (partnerPattern B f).card = j

omit [Fintype α] in
theorem mem_patternCell_pi (A : Fin k → Finset α) (B : Finset α) (I : Finset (Fin k))
    (f : Fin k → α) :
    f ∈ Fintype.piFinset (patternCell A B I) ↔ f ∈ Fintype.piFinset A ∧ partnerPattern B f = I := by
  simp only [Fintype.mem_piFinset, partnerPattern, Finset.ext_iff, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    constructor
    · intro i
      specialize h i
      unfold patternCell at h
      split at h
      · exact (mem_inter.mp h).1
      · exact (mem_sdiff.mp h).1
    · intro i
      specialize h i
      by_cases hi : i ∈ I
      · simp [patternCell, hi] at h
        exact iff_of_true h.2 hi
      · simp [patternCell, hi] at h
        exact iff_of_false h.2 hi
  · rintro ⟨h, h'⟩ i
    by_cases hi : i ∈ I <;> simp [patternCell, hi, h i, h' i]

omit [Fintype α] in
theorem patternCountEvent_sum (A : Fin k → Finset α) (B : Finset α) (j : ℕ) :
    (patternCountEvent A B j).card =
      ∑ I ∈ (univ : Finset (Fin k)).powersetCard j, ∏ i, (patternCell A B I i).card := by
  have hm : Set.MapsTo (partnerPattern (k := k) B) (↑(patternCountEvent A B j))
      (↑((univ : Finset (Fin k)).powersetCard j)) := by
    intro f hf
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hf).2⟩
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro I hI
  rw [← Fintype.card_piFinset]
  congr 1
  ext f
  rw [mem_filter, mem_patternCell_pi, patternCountEvent, mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [h.2, (mem_powersetCard.mp hI).2]⟩,h.2⟩⟩

theorem patternPair_sum (A B : Finset α) (k j : ℕ) :
    (patternCountEvent (fun _ : Fin k => univ) A j ∩
      patternCountEvent (fun _ => univ) B j).card =
      ∑ I ∈ (univ : Finset (Fin k)).powersetCard j,
        (patternCountEvent (patternCell (fun _ => univ) A I) B j).card := by
  have hm : Set.MapsTo (partnerPattern (k := k) A)
      (↑(patternCountEvent (fun _ : Fin k => univ) A j ∩
        patternCountEvent (fun _ => univ) B j))
      (↑((univ : Finset (Fin k)).powersetCard j)) := by
    intro f hf
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp (mem_inter.mp hf).1).2⟩
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro I hI
  congr 1
  ext f
  simp only [patternCountEvent, mem_filter, mem_inter, mem_patternCell_pi]
  constructor
  · rintro ⟨⟨⟨h,_⟩,⟨_,hb⟩⟩,ha⟩
    exact ⟨⟨h,ha⟩,hb⟩
  · rintro ⟨⟨h,ha⟩,hb⟩
    exact ⟨⟨⟨h,by rw [ha, (mem_powersetCard.mp hI).2]⟩,⟨h,hb⟩⟩,ha⟩

omit [Fintype α] in
theorem patternCountEvent_binomial (A B : Finset α) (k j : ℕ) :
    (patternCountEvent (fun _ : Fin k => A) B j).card =
      k.choose j * ((A ∩ B).card ^ j * (A \ B).card ^ (k-j)) := by
  rw [patternCountEvent_sum]
  have h (I : Finset (Fin k)) (hI : I ∈ univ.powersetCard j) :
      (∏ i, (patternCell (fun _ => A) B I i).card) =
        (A ∩ B).card ^ j * (A \ B).card ^ (k-j) := by
    have h1 : (univ.filter fun i => i ∈ I) = I := by ext; simp
    have h2 := card_filter_add_card_filter_not (s := univ) (fun i => i ∈ I)
    rw [h1, (mem_powersetCard.mp hI).2, card_univ, Fintype.card_fin] at h2
    have h3 : (univ.filter fun i => i ∉ I).card = k-j := by omega
    simp only [patternCell, apply_ite Finset.card]
    rw [prod_ite, prod_const, prod_const, h1, (mem_powersetCard.mp hI).2, h3]
  rw [sum_congr rfl h, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

end PrimeShifts
