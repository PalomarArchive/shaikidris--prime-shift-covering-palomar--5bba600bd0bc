module
public import PartnerOneSourceLimit
public import Mathlib.Data.Nat.ModEq
@[expose] public section

/-!
# Exact windows of length M w in a fixed residue class

Using the same finite block on both sides automatically clips at the
right endpoint. The start can move through a whole residue period.
-/

namespace PrimeShifts
open Finset Real

def partnerWindow (P : Finset ℕ) (w M a x : ℕ) :=
  P.filter fun n => n % w = a ∧ x < n ∧ n ≤ x+M*w

def partnerWindowGrid (lo hi w : ℕ) :=
  ((range w).filter (w.Coprime ·)) ×ˢ Ioc lo (hi+w)

noncomputable def partnerWindowWeight (P : Finset ℕ) (w M a x : ℕ) : ℝ :=
  ((w.totient:ℝ) / (M*w:ℕ)) * ∑ n ∈ partnerWindow P w M a x, log n

noncomputable def partnerWindowMiss (L W : ℝ) : ℝ :=
  if |W-1| ≤ 1/L then 0 else 1

theorem partnerWindowMiss_nonneg (L W : ℝ) : 0 ≤ partnerWindowMiss L W := by
  unfold partnerWindowMiss
  split <;> norm_num

noncomputable def partnerWindowMisses (P : Finset ℕ) (lo hi w M : ℕ) (L : ℝ) : ℝ :=
  ∑ t ∈ partnerWindowGrid lo hi w, partnerWindowMiss L (partnerWindowWeight P w M t.1 t.2)

theorem partner_window_card (P : Finset ℕ) (X β : ℝ) (w p i : ℕ) (hi : i < w) :
    (partnerWindow P w (⌊X^β⌋₊/w) (p%w) (p+i)).card =
      (partnerHits P (partnerProgressionPool X β w) p).card := by
  let s := partnerProgressionPool X β w
  let M := ⌊X^β⌋₊/w
  have hw : 0 < w := by omega
  symm
  refine card_bij (fun t _ => p+t.val) ?_ ?_ ?_
  · intro t ht
    have h := (mem_filter.mp ht).2
    obtain ⟨j,hj,he⟩ := mem_image.mp t.property
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    have h₁ := Nat.mul_le_mul_right w hl
    have h₂ := Nat.mul_le_mul_right w hu
    rw [one_mul] at h₁
    refine mem_filter.mpr ⟨h,?_,by omega,by omega⟩
    rw [← he]
    simp
  · intro a _ b _ h
    exact Subtype.ext (Nat.add_left_cancel h)
  intro n hn
  obtain ⟨hp,he,hlo,hhi⟩ := mem_filter.mp hn
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add (show p ≤ n by omega)).mp he.symm
  rw [mul_comm w j] at hj
  have hj₁ : 1 ≤ j := by
    by_contra! h
    rw [show j = 0 by omega,zero_mul] at hj
    omega
  have hj₂ : j ≤ M := by
    by_contra! h
    have hmul := Nat.mul_le_mul_right w (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hmul
    change n ≤ p+i+M*w at hhi
    omega
  have ht : j*w ∈ s := mem_image.mpr ⟨j,mem_Icc.mpr ⟨hj₁,hj₂⟩,rfl⟩
  refine ⟨⟨j*w,ht⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,hj.symm⟩
  exact hj ▸ hp

theorem partner_window_disjoint (w p q i j : ℕ) (hi : i < w) (hj : j < w)
    (hc : p % w = q % w) (he : p + i = q + j) : p = q ∧ i = j := by
  have aux (a b : ℕ) (h : a < b) (hc : a % w = b % w) : a + w ≤ b := by
    obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add h.le).mp hc
    have ht' : 1 ≤ t := by
      by_contra! h₀
      rw [show t = 0 by omega,mul_zero] at ht
      omega
    have := Nat.mul_le_mul_left w ht'
    omega
  rcases lt_trichotomy p q with h|h|h
  · have := aux p q h hc
    omega
  · omega
  have := aux q p h hc.symm
  omega

end PrimeShifts
