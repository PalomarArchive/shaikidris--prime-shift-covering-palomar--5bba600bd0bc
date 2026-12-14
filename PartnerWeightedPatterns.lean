module
public import PartnerSubsetTransfer
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
@[expose] public section

/-!
# A factorial bound for weighted patterns of hits

Expand the power into ordered words. The distinct words over each
support have identical weights. Removing the repeated letters only
decreases the sum for nonnegative weights.
-/

namespace PrimeShifts
open Finset

theorem partner_weighted_patterns {α : Type*} [Fintype α] [DecidableEq α]
    (j : ℕ) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ I ∈ (univ : Finset α).powersetCard j, ∏ i ∈ I, w i) * j.factorial ≤
      (∑ i, w i)^j := by
  classical
  let F := (univ : Finset α).powersetCard j
  have hs (u : ↥F) : u.val.card = j := (mem_powersetCard.mp u.property).2
  let e (u : ↥F) : Fin j ≃ ↥u.val :=
    (Fintype.equivFinOfCardEq (by simp [hs u])).symm
  let encode (x : ↥F × Equiv.Perm (Fin j)) (i : Fin j) : α := (e x.1 (x.2 i)).val
  have recover (x : ↥F × Equiv.Perm (Fin j)) :
      univ.image (encode x) = x.1.val := by
    ext a
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (e x.1 (x.2 i)).property
    · intro h
      obtain ⟨i,hi⟩ := (x.2.trans (e x.1)).surjective ⟨a,h⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  have hinj : Function.Injective encode := by
    rintro ⟨u,σ⟩ ⟨v,τ⟩ he
    have huv : u = v := by
      apply Subtype.ext
      exact (recover (u,σ)).symm.trans (by rw [he]; exact recover (v,τ))
    subst v
    have hστ : σ = τ := by
      apply Equiv.ext
      intro i
      apply (e u).injective
      exact Subtype.ext (congrFun he i)
    rw [hστ]
  have term (x : ↥F × Equiv.Perm (Fin j)) :
      (∏ i, w (encode x i)) = ∏ a ∈ x.1.val, w a := by
    have h : Function.Injective (encode x) :=
      Subtype.val_injective.comp ((e x.1).injective.comp x.2.injective)
    exact (prod_image h.injOn).symm.trans (by rw [recover x])
  have hpow : (∑ i, w i)^j = ∑ f : Fin j → α, ∏ i, w (f i) := by
    simpa using (Fintype.prod_sum (κ := fun _ : Fin j => α) (fun _ a => w a))
  rw [hpow]
  refine le_trans (b := ∑ f ∈ univ.image encode, ∏ i, w (f i)) ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ => prod_nonneg fun i _ => hw _))
  rw [sum_image hinj.injOn]
  simp_rw [term]
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum]
  rw [mul_comm]
  exact le_of_eq (congrArg (fun a : ℝ => (j.factorial:ℝ) * a)
    (F.sum_attach (fun u => ∏ i ∈ u, w i)).symm)

end PrimeShifts
