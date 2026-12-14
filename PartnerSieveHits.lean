module
public import PartnerAffineSieve
public import PartnerPrescribedBlock
@[expose] public section

/-!
# Sifting simultaneous hits in the actual list of positive shifts
-/

namespace PrimeShifts
open Real Filter Finset

private theorem partner_hit_index (X β : ℝ) (w : ℕ) (hw : 0 < w)
    (t : ↥(partnerProgressionPool X β w)) :
    t.val/w-1 < ⌊X ^ β⌋₊/w ∧ w+w*(t.val/w-1) = t.val := by
  obtain ⟨i,hi,he⟩ := mem_image.mp t.property
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  rw [← he, Nat.mul_div_cancel _ hw]
  refine ⟨by omega,?_⟩
  conv => lhs; lhs; rw [← mul_one w]
  rw [← mul_add, Nat.add_sub_of_le hl, mul_comm]

theorem partner_actual_affine_sieve (X β : ℝ) (w p q : ℕ)
    (hx : 1 ≤ X) (hβ : β ≤ 1) (hw : 0 < w) (hp : p ∈ partnerBlock X)
    (hpq : p < q) (hM : 2 ≤ ⌊X ^ β⌋₊ / w) :
    let s := partnerProgressionPool X β w
    let P := partnerBlock X
    ((partnerHits P s p ∩ partnerHits P s q).card:ℝ) * (2*w).totient ≤
      ((2*w:ℕ):ℝ) * partnerSieveCost (⌊X ^ β⌋₊ / w) (2*w*(q-p)) := by
  let s := partnerProgressionPool X β w
  let P := partnerBlock X
  let S := partnerHits P s p ∩ partnerHits P s q
  let f (t : ↥s) := t.val/w-1
  have hinj : Function.Injective f := by
    intro t t' he
    apply Subtype.ext
    change t.val/w - 1 = t'.val/w - 1 at he
    exact (partner_hit_index X β w hw t).2.symm.trans
      (by rw [he]; exact (partner_hit_index X β w hw t').2)
  have hI : S.image f ⊆ range (⌊X ^ β⌋₊ / w) := by
    intro i hi
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (partner_hit_index X β w hw t).1
  have hz : sieveCutoffRoot (⌊X ^ β⌋₊ / w)^2 < p := by
    have h₀ := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hw' := Nat.div_le_self ⌊X ^ β⌋₊ w
    have hb := Nat.floor_mono (rpow_le_self_of_one_le hx hβ)
    obtain ⟨hm,hm',_⟩ := cutoff_facts (⌊X ^ β⌋₊ / w) (by omega)
    exact lt_of_le_of_lt ((Nat.pow_le_pow_right hm (by decide : 2 ≤ 32)).trans
      (hm'.trans (hw'.trans hb))) h₀
  have hbound := partner_affine_sieve (⌊X ^ β⌋₊ / w) (p+w) w (q-p) (2*w) (S.image f)
    hM (by positivity) (even_two.mul_right w) (dvd_mul_left _ _) (by omega) hI
  rw [card_image_of_injective _ hinj] at hbound
  apply hbound
  intro i hi
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
  obtain ⟨htp,htq⟩ := mem_inter.mp ht
  have hp' : (p+t.val).Prime := (mem_filter.mp (mem_filter.mp htp).2).2
  have hq' : (q+t.val).Prime := (mem_filter.mp (mem_filter.mp htq).2).2
  have he : w+w*f t = t.val := (partner_hit_index X β w hw t).2
  rw [show p+w+w*f t = p+t.val by omega, show p+w+(q-p)+w*f t = q+t.val by omega]
  exact ⟨hp',hq',by omega⟩

end PrimeShifts
