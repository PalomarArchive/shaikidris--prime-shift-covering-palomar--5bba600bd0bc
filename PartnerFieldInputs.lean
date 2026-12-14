module
public import PartnerOneDrawLimit
@[expose] public section

/-!
# Prime distribution inputs for the random shift list

For b = w/(φ(w) log X) the inequality b ≥ 1/log X allows us to
use R b² for the absolute error in (B.5a). (B.5b) needs no lower bound.
The ceiling in the number of draws costs at most one extra b.
-/

namespace PrimeShifts
open Finset Real

/-- A deterministic one- and two-source condition on successful shifts. -/
structure PartnerSourceEstimates (P A s : Finset ℕ) (C v b τ R E : ℝ) : Prop where
  good : A ⊆ P
  bad : ((P \ A).card:ℝ) ≤ τ * ((P.card:ℝ) * exp (-((1+C*log C)*v)))
  hit : ∀ p ∈ A, |partnerRate P s p - b| ≤ R*b^2
  overlap : ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
    ((partnerHits P s p ∩ partnerHits P s q).card:ℝ) ≤ E*b^2*s.card

theorem partner_ceil_size (b v : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) (hv : 1 ≤ v) :
    v ≤ (⌈v/b⌉₊:ℝ)*b ∧ (⌈v/b⌉₊:ℝ)*b ≤ v+b ∧ (⌈v/b⌉₊:ℝ)*b ≤ 2*v := by
  have hl := (div_le_iff₀ hb).mp (Nat.le_ceil (v/b))
  have hu := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ v) hb.le)).le hb.le
  rw [add_mul, div_mul_cancel₀ _ hb.ne', one_mul] at hu
  exact ⟨hl,hu,by linarith⟩

theorem partner_source_to_pool (P A s : Finset ℕ) (C v b τ R E : ℝ)
    (hP : 0 < P.card) (hs : 0 < s.card) (hK : ⌈v/b⌉₊^2 ≤ s.card)
    (hv : 1 ≤ v) (hb : 0 < b) (hb1 : b ≤ 1/8) (hc : C*b ≤ 1)
    (hR : 0 ≤ R) (hr : R*b ≤ 1/2) (hE : 0 ≤ E) (hτ : 0 ≤ τ)
    (h : PartnerSourceEstimates P A s C v b τ R E) :
    PartnerPoolBounds P A s ⌈v/b⌉₊ C v (2*b) ((2*R+1)*b) τ (4*E) := by
  let k := ⌈v/b⌉₊
  obtain ⟨hl,hu,hu'⟩ := partner_ceil_size b v hb (by linarith) hv
  have hv0 : 0 < v := by linarith
  have hs0 : 0 < (s.card:ℝ) := by exact_mod_cast hs
  have hsmall := mul_le_mul_of_nonneg_right hr hb.le
  have hsize : C*v ≤ (k:ℝ) := by
    apply le_of_mul_le_mul_right _ hb
    linarith only [hl,mul_le_mul_of_nonneg_right hc hv0.le]
  have hlow (p) (hp : p ∈ A) :
      b/2*s.card ≤ ((partnerHits P s p).card:ℝ) := by
    apply (le_div_iff₀ hs0).mp
    change b/2 ≤ partnerRate P s p
    linarith only [(abs_le.mp (h.hit p hp)).1,hsmall]
  refine ⟨h.good,hP,hs,hK,hsize,hv0,by positivity,by linarith,by positivity,
    hτ,by positivity,h.bad,?_,?_⟩
  · intro p hp
    have he := abs_le.mp (h.hit p hp)
    refine ⟨by linarith only [he.2,hsmall,hb],?_⟩
    have ht := mul_le_mul_of_nonneg_right hu' (mul_nonneg hR hb.le)
    have hu0 := mul_le_mul_of_nonneg_right hv hb.le
    have hk : 0 ≤ (⌈v/b⌉₊:ℝ) := Nat.cast_nonneg _
    apply abs_le.mpr
    constructor
    · linarith only [hl,ht,mul_le_mul_of_nonneg_left he.1 hk, mul_pos hb hv0]
    · linarith only [hu,ht,mul_le_mul_of_nonneg_left he.2 hk,hu0]
  · intro p hp q hq hpq
    have h1 := mul_le_mul_of_nonneg_left (h.overlap p hp q hq hpq) hs0.le
    have h2 := mul_le_mul (hlow p hp) (hlow q hq) (by positivity) (by positivity)
    linarith only [h1,mul_le_mul_of_nonneg_left h2 hE]

end PrimeShifts
