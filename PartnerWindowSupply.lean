module
public import PartnerWindowCharge
@[expose] public section

/-!
# Prime supply from the same weighted windows

A prime can contribute at most M w times across the entire grid.
The elementary inequality 1 ≤ 2 W + 1[|W-1| > 1/L] then gives a lower
bound for the number of primes without any individual class asymptotic.
-/

namespace PrimeShifts
open Finset Real

private theorem partner_grid_multiplicity (lo hi w M n : ℕ) :
    ((partnerWindowGrid lo hi w).filter
      (fun t => n%w = t.1 ∧ t.2 < n ∧ n ≤ t.2+M*w)).card ≤ M*w := by
  let S := (partnerWindowGrid lo hi w).filter
    (fun t => n%w = t.1 ∧ t.2 < n ∧ n ≤ t.2+M*w)
  let f (t : ℕ × ℕ) := n-t.2
  have hf : S.image f ⊆ Icc 1 (M*w) := by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    obtain ⟨_,_,hl,hu⟩ := mem_filter.mp ht
    exact mem_Icc.mpr (by unfold f; omega)
  have hn : Set.InjOn f ↑S := by
    intro a ha b hb he
    obtain ⟨_,ha',hl,_⟩ := mem_filter.mp ha
    obtain ⟨_,hb',hl',_⟩ := mem_filter.mp hb
    unfold f at he
    exact Prod.ext (ha'.symm.trans hb') (by omega)
  have h := card_le_card hf
  rw [card_image_of_injOn hn,Nat.card_Icc,Nat.add_sub_cancel] at h
  exact h

theorem partner_window_total_le (P : Finset ℕ) (lo hi w M : ℕ) (L : ℝ)
    (hL : 1 ≤ L) (hw : 0 < w) (hm : 0 < M)
    (hlog : ∀ n ∈ P, L ≤ log n ∧ log n ≤ L+1) :
    ∑ t ∈ partnerWindowGrid lo hi w, partnerWindowWeight P w M t.1 t.2 ≤
      (w.totient:ℝ) * P.card * (L+1) := by
  have hm' : 0 < ((M*w:ℕ):ℝ) := by positivity
  have h (n : ℕ) (hn : n ∈ P) :
      (∑ t ∈ partnerWindowGrid lo hi w,
        if n%w = t.1 ∧ t.2 < n ∧ n ≤ t.2+M*w then log n else 0) ≤
      ((M*w:ℕ):ℝ) * (L+1) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul (Nat.cast_le.mpr (partner_grid_multiplicity lo hi w M n)) (hlog n hn).2
      (zero_le_one.trans (hL.trans (hlog n hn).1)) hm'.le
  unfold partnerWindowWeight partnerWindow
  simp_rw [sum_filter]
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  field_simp

theorem partner_supply_from_windows (P : Finset ℕ) (lo hi w M : ℕ) (L Y : ℝ)
    (hL : 2 ≤ L) (hw : 0 < w) (hm : 0 < M)
    (hlog : ∀ n ∈ P, L ≤ log n ∧ log n ≤ L+1)
    (hY : Y ≤ ((hi+w-lo:ℕ):ℝ))
    (he : partnerWindowMisses P lo hi w M L ≤ w.totient * Y / 2) :
    Y / (8*L) ≤ P.card := by
  let G := partnerWindowGrid lo hi w
  let F (t : ℕ × ℕ) := partnerWindowWeight P w M t.1 t.2
  have h (t : ℕ × ℕ) (_ : t ∈ G) : (1:ℝ) ≤ 2*F t + partnerWindowMiss L (F t) := by
    have ht : 0 ≤ F t := mul_nonneg (by positivity) (sum_nonneg fun n hn =>
      (by linarith only [hL] : 0 ≤ L).trans (hlog n (mem_filter.mp hn).1).1)
    unfold partnerWindowMiss
    split
    · rename_i hgood
      have hhalf : 1/L ≤ 1/2 := by
        rw [div_le_div_iff₀ (by linarith : 0 < L) (by norm_num : (0:ℝ)<2)]
        linarith
      linarith only [(abs_le.mp hgood).1,hhalf]
    linarith only [ht]
  have hsum := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← mul_sum] at hsum
  have hcard : G.card = w.totient * (hi+w-lo) := by
    unfold G partnerWindowGrid
    rw [card_product,Nat.card_Ioc,Nat.totient_eq_card_coprime]
  rw [hcard,Nat.cast_mul] at hsum
  have ht : 0 < (w.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hw
  have hbound := partner_window_total_le P lo hi w M L (by linarith) hw hm hlog
  have hull := (mul_le_mul_of_nonneg_left hY ht.le).trans
    (hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℝ) ≤ 2)) he))
  apply (div_le_iff₀ (by linarith : 0 < 8*L)).mpr
  apply le_of_mul_le_mul_left _ ht
  linarith only [hull,mul_le_mul_of_nonneg_left (show 1 ≤ L by linarith)
    (mul_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) P.card))]

end PrimeShifts
