module
public import PartnerWindowRate
@[expose] public section

/-!
# Disjoint bad-source windows

Each bad source prime charges w distinct grid entries in its own class.
The grid includes the w extra starts needed to retain the right edge.
-/

namespace PrimeShifts
open Finset Real

noncomputable def partnerAccurate (P s : Finset ℕ) (L b : ℝ) :=
  P.filter fun p => |partnerRate P s p - b| ≤ 2*b/L

theorem partner_window_charge (X β L : ℝ) (lo hi w : ℕ) (P : Finset ℕ)
    (hw : 0 < w) (hM : 0 < ⌊X^β⌋₊/w) (hl : 1 ≤ L)
    (hgrid : ∀ p ∈ P, lo < p ∧ p ≤ hi ∧ w.Coprime (p%w))
    (hlog : ∀ n ∈ P, L ≤ log n ∧ log n ≤ L+1) :
    let A := partnerAccurate P (partnerProgressionPool X β w) L (partnerBaseRate L w)
    ((P \ A).card:ℝ) * w ≤ partnerWindowMisses P lo hi w (⌊X^β⌋₊/w) L := by
  intro A
  let S := (P \ A) ×ˢ range w
  let f (x : ℕ × ℕ) := (x.1%w,x.1+x.2)
  let g (t : ℕ × ℕ) := partnerWindowMiss L (partnerWindowWeight P w (⌊X^β⌋₊/w) t.1 t.2)
  have hs : S.image f ⊆ partnerWindowGrid lo hi w := by
    intro t ht
    obtain ⟨⟨p,i⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hi'⟩ := mem_product.mp h
    obtain ⟨hx,hy,hc⟩ := hgrid p (mem_sdiff.mp hp).1
    have hi₀ : i < w := mem_range.mp hi'
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt p hw),hc⟩,
      mem_Ioc.mpr (show lo < p+i ∧ p+i ≤ hi+w by omega)⟩
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    have h := partner_window_disjoint w x.1 y.1 x.2 y.2
      (mem_range.mp (mem_product.mp hx).2) (mem_range.mp (mem_product.mp hy).2) h1 h2
    exact Prod.ext h.1 h.2
  have hc (x : ℕ × ℕ) (hx : x ∈ S) : (1:ℝ) ≤ g (f x) := by
    obtain ⟨hp,hi⟩ := mem_product.mp hx
    obtain ⟨hp',hbad⟩ := mem_sdiff.mp hp
    have he : 1/L < |partnerWindowWeight P w (⌊X^β⌋₊/w) (x.1%w) (x.1+x.2) - 1| := by
      exact lt_of_not_ge fun he => hbad (mem_filter.mpr ⟨hp',
        partner_window_rate X β L w _ _ (mem_range.mp hi) hl hM P hlog he⟩)
    exact le_of_eq (ite_eq_right he.not_ge).symm
  have hu := sum_le_sum hc
  rw [sum_const,nsmul_eq_mul,mul_one,← sum_image inj] at hu
  have hcard : S.card = (P \ A).card * w := by simp [S]
  rw [hcard,Nat.cast_mul] at hu
  exact hu.trans (sum_le_sum_of_subset_of_nonneg hs (fun t _ _ => partnerWindowMiss_nonneg _ _))

end PrimeShifts
