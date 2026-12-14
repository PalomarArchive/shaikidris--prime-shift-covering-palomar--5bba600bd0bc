module
public import PartnerFieldInputs
@[expose] public section

/-!
# Uniform partner costs with the ceiling budget

Mean and pair errors both cost O(vb). Summing the pair errors over
the frequencies costs O(v²b). Only the latter smallness is needed.
-/

namespace PrimeShifts
open Finset Real Filter
open scoped Topology

theorem partner_losses_le (C R E v b : ℝ) (hC : 1 ≤ C) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hv : 1 ≤ v) (hb : 0 < b) (hb1 : b ≤ 1) :
    0 ≤ partnerMeanLoss ⌈v/b⌉₊ (C*v) v (2*b) ((2*R+1)*b) ∧
    partnerMeanLoss ⌈v/b⌉₊ (C*v) v (2*b) ((2*R+1)*b) ≤
      (C^2+(C+1)*(2*R+1)+2*C+8)*(v^2*b) ∧
    0 ≤ ((partnerFrequencies C v).card:ℝ) * (2*partnerPairLoss ⌈v/b⌉₊ (C*v) (2*b) (4*E)) ∧
    ((partnerFrequencies C v).card:ℝ) * (2*partnerPairLoss ⌈v/b⌉₊ (C*v) (2*b) (4*E)) ≤
      (2*(C+1)*(64*E+8*C+(4*E+1)*C^2))*(v^2*b) := by
  have hc : 0 < C := by linarith
  have hv' : 0 < v := by linarith
  obtain ⟨hl,_,hu⟩ := partner_ceil_size b v hb hb1 hv
  have hk : 0 < (⌈v/b⌉₊:ℝ) := by
    by_contra! h
    linarith only [hl,hv',mul_nonpos_of_nonpos_of_nonneg h hb.le]
  have hq : (C*v)^2 / (⌈v/b⌉₊:ℝ) ≤ C^2*v*b := by
    apply (div_le_iff₀ hk).mpr
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ C^2*v by positivity)]
  have hcard : ((partnerFrequencies C v).card:ℝ) ≤ (C+1)*v := by
    rw [partnerFrequencies, card_range, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ C*v by positivity)]
  refine ⟨by unfold partnerMeanLoss; positivity,?_,by unfold partnerPairLoss; positivity,?_⟩
  · have h1 : partnerMeanLoss ⌈v/b⌉₊ (C*v) v (2*b) ((2*R+1)*b) ≤
        (C^2+(C+1)*(2*R+1)+2*C+8)*(v*b) := by
      unfold partnerMeanLoss
      linarith only [hq,mul_le_mul_of_nonneg_right hu hb.le]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul_of_nonneg_right (by nlinarith : v ≤ v^2) hb.le
  · have h1 : partnerPairLoss ⌈v/b⌉₊ (C*v) (2*b) (4*E) ≤
        (64*E+8*C+(4*E+1)*C^2)*(v*b) := by
      unfold partnerPairLoss
      have hid : (C*v)*(C*v*(4*E)/(⌈v/b⌉₊:ℝ)) = (4*E)*((C*v)^2/(⌈v/b⌉₊:ℝ)) := by ring
      linarith only [hid,hq,mul_le_mul_of_nonneg_left hq hE,
        mul_le_mul_of_nonneg_right hu (show 0 ≤ E*b by positivity)]
    refine (mul_le_mul hcard (mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 2 by norm_num))
      (by unfold partnerPairLoss; positivity) (by positivity)).trans ?_
    exact le_of_eq (by ring)

theorem partner_cost_limits {ι : Type*} {l : Filter ι} (C R E : ℝ) (v b τ : ι → ℝ)
    (hC : 1 ≤ C) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hvb : ∀ᶠ x in l, 1 ≤ v x ∧ 0 < b x ∧ b x ≤ 1)
    (hsmall : Tendsto (fun x => (v x)^2*b x) l (𝓝 0)) (ht : Tendsto τ l (𝓝 0)) :
    Tendsto (fun x => 2*(τ x + partnerMeanLoss ⌈v x/b x⌉₊ (C*v x) (v x)
      (2*b x) ((2*R+1)*b x))) l (𝓝 0) ∧
    Tendsto (fun x => ((partnerFrequencies C (v x)).card:ℝ) *
      (2*partnerPairLoss ⌈v x/b x⌉₊ (C*v x) (2*b x) (4*E))) l (𝓝 0) := by
  have hh := hvb.mono (fun x h => partner_losses_le C R E (v x) (b x) hC hR hE h.1 h.2.1 h.2.2)
  have h1 := hsmall.const_mul (C^2+(C+1)*(2*R+1)+2*C+8)
  have h2 := hsmall.const_mul (2*(C+1)*(64*E+8*C+(4*E+1)*C^2))
  rw [mul_zero] at h1 h2
  have h3 := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (hh.mono (fun _ h => h.1)) (hh.mono (fun _ h => h.2.1))
  exact ⟨by simpa only [add_zero,mul_zero] using (ht.add h3).const_mul 2,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (hh.mono (fun _ h => h.2.2.1)) (hh.mono (fun _ h => h.2.2.2))⟩

end PrimeShifts
