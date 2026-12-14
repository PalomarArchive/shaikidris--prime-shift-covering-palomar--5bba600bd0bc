module
public import PartnerOverlapBound
@[expose] public section

/-!
# The common-list relative law from the one-source estimate

No pair estimate is assumed. The error scale R b / log X is the one
in (B.5a). The discard budget is normalized by the rarest cell bound.
-/

namespace PrimeShifts
open Finset Real Filter
open scoped Topology

structure PartnerOneSource (P A s : Finset ℕ) (C v L b τ R : ℝ) : Prop where
  good : A ⊆ P
  bad : ((P \ A).card:ℝ) ≤ τ * ((P.card:ℝ) * exp (-((1+C*log C)*v)))
  hit : ∀ p ∈ A, |partnerRate P s p - b| ≤ R*b/L

theorem partner_prescribed_block_of_one_source {ι : Type*} {l : Filter ι}
    (X v τ : ι → ℝ) (w : ι → ℕ) (A : ι → Finset ℕ) (β C c₀ R : ℝ)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hC : 1 ≤ C) (hc : 0 < c₀) (hR : 0 ≤ R)
    (hP : ShortIntervalPrimeSupply (3/4))
    (hX : Tendsto X l atTop) (hτ : Tendsto τ l (𝓝 0))
    (h : ∀ᶠ x in l, 1 ≤ v x ∧ v x ≤ c₀ * partnerIntensityMax (X x) ∧
      PartnerChosenModulus (X x) (v x) (w x) ∧ 0 ≤ τ x ∧
      PartnerOneSource (partnerBlock (X x)) (A x) (partnerProgressionPool (X x) β (w x))
        C (v x) (log (X x)) (partnerBaseRate (log (X x)) (w x)) (τ x) R) :
    ∀ z : ℝ, 0 < z → Tendsto (fun x =>
      partnerFailure (partnerBlock (X x)) (partnerProgressionPool (X x) β (w x))
        ⌈v x / partnerBaseRate (log (X x)) (w x)⌉₊ C (v x) z) l (𝓝 0) := by
  obtain ⟨E,hE,he⟩ := partner_overlap_bound β c₀ hβ hβ' hc
  obtain ⟨_,hg⟩ := partner_modulus_bounds β hβ
  refine partner_prescribed_block_of_source_estimates X v τ w A β C c₀ R E
    hβ hC hR hE.le hP hX hτ ?_
  filter_upwards [h,hX.eventually he,hX.eventually hg,hX.eventually (eventually_gt_atTop 1)]
    with x hx hpair hrate hx'
  obtain ⟨hv,hc',hw,ht,hs⟩ := hx
  refine ⟨hv,hc',hw.admissible,ht,hs.good,hs.bad,?_,?_⟩
  · intro p hp
    have hl := log_pos hx'
    have hb := (hrate (v x) hv (w x) hw.admissible).1
    have hb' := pos_of_mul_pos_left (zero_lt_one.trans_le hb) hl.le
    refine (hs.hit p hp).trans ?_
    rw [div_le_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg hR hb'.le)]
  · intro p hp q hq hpq
    exact hpair (v x) hv hc' (w x) hw p (hs.good hp) q (hs.good hq) hpq

end PrimeShifts
