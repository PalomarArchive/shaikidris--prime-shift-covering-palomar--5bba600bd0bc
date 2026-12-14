module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Passing from independent draws to a uniform subset

Order every exceptional K-element subset in all K! ways. Each resulting
draw is distinct. The argument charges the collision loss once, after
taking the union over partner frequencies.
-/

namespace PrimeShifts
open Finset

/-- A lower bound for the number of collision-free draws. -/
theorem descFactorial_half_pow (M K : ℕ) (hM : 0 < M) (hK : K^2 ≤ M) :
    (M:ℝ)^K ≤ 2 * (M.descFactorial K : ℝ) := by
  have aux (k : ℕ) (hk : k ≤ M) :
      (M:ℝ)^k * (2*M - (k:ℝ)*((k:ℝ)-1)) ≤ 2*M*(M.descFactorial k : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hx : k ≤ M := by omega
      have h := mul_le_mul_of_nonneg_left (ih hx)
        (sub_nonneg.mpr (show (k:ℝ) ≤ M by exact_mod_cast hx))
      have ht : 0 ≤ (k:ℝ) * ((k:ℝ)-1) := by
        cases k with
        | zero => simp
        | succ i => push_cast; ring_nf; positivity
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hx, pow_succ]
      push_cast
      linarith only [h, mul_nonneg (show 0 ≤ (M:ℝ)^k * k by positivity) ht]
  have hKM : K ≤ M := le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) K) hK
  have hK' : (K:ℝ)^2 ≤ M := by exact_mod_cast hK
  have hle : (M:ℝ) ≤ 2*M - (K:ℝ)*((K:ℝ)-1) := by
    linarith [Nat.cast_nonneg (α := ℝ) K]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < M by exact_mod_cast hM)
  linarith only [aux K hKM, mul_le_mul_of_nonneg_left hle (show 0 ≤ (M:ℝ)^K by positivity)]

variable {α : Type*} [DecidableEq α]

/-- A set of bad draws B includes every ordering of each bad subset in F.
There is no restriction on the behavior of a draw with a repeated value. -/
theorem bad_subset_count_le (s : Finset α) (k : ℕ) (F : Finset (Finset α))
    (B : Finset (Fin k → ↥s)) (hF : F ⊆ s.powersetCard k)
    (hB : ∀ f : Fin k → ↥s, (univ.image (fun i => (f i : α))) ∈ F → f ∈ B) :
    F.card * k.factorial ≤ B.card := by
  classical
  have hs (u : ↥F) : (u.val ⊆ s) ∧ u.val.card = k :=
    mem_powersetCard.mp (hF u.property)
  let e (u : ↥F) : Fin k ≃ ↥u.val :=
    (Fintype.equivFinOfCardEq (by simp [(hs u).2])).symm
  let encode (x : ↥F × Equiv.Perm (Fin k)) (i : Fin k) : ↥s :=
    ⟨(e x.1 (x.2 i)).val, (hs x.1).1 (e x.1 (x.2 i)).property⟩
  have recover (x : ↥F × Equiv.Perm (Fin k)) :
      univ.image (fun i => (encode x i : α)) = x.1.val := by
    ext a
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (e x.1 (x.2 i)).property
    · intro h
      obtain ⟨i,hi⟩ := (x.2.trans (e x.1)).surjective ⟨a,h⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  have inj : Function.Injective encode := by
    rintro ⟨u,σ⟩ ⟨v,τ⟩ he
    have huv : u = v := by
      apply Subtype.ext
      exact (recover (u,σ)).symm.trans (by rw [he]; exact recover (v,τ))
    subst v
    have hστ : σ = τ := by
      apply Equiv.ext
      intro i
      apply (e u).injective
      exact Subtype.ext (congrArg (fun x : ↥s => x.val) (congrFun he i))
    rw [hστ]
  have sub : univ.image encode ⊆ B := by
    intro f hf
    obtain ⟨x,_,rfl⟩ := mem_image.mp hf
    exact hB _ (by rw [recover x]; exact x.1.property)
  have hc := card_le_card sub
  rw [card_image_of_injective _ inj, card_univ, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_perm, Fintype.card_fin] at hc
  exact hc

/-- Conditioning on distinct draws costs a factor of at most two in
failure probability, uniformly once the square of the list size fits. -/
theorem subset_failure_le_twice (s : Finset α) (k : ℕ) (F : Finset (Finset α))
    (B : Finset (Fin k → ↥s)) (hs : 0 < s.card) (hk : k^2 ≤ s.card)
    (hF : F ⊆ s.powersetCard k)
    (hB : ∀ f : Fin k → ↥s, (univ.image (fun i => (f i : α))) ∈ F → f ∈ B) :
    (F.card : ℝ) / (s.powersetCard k).card ≤
      2 * ((B.card : ℝ) / Fintype.card (Fin k → ↥s)) := by
  have hk' := le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) k) hk
  have hc : 0 < (s.card.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk'
  have hd := descFactorial_half_pow s.card k hs hk
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hd
  have hf : (F.card : ℝ) * k.factorial ≤ B.card := by
    exact_mod_cast bad_subset_count_le s k F B hF hB
  rw [card_powersetCard, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) F.card),
    mul_le_mul_of_nonneg_right hf hc.le]

end PrimeShifts
