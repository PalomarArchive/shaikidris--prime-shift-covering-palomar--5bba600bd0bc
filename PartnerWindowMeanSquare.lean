module
public import PartnerWindowDecay
@[expose] public section

/-!
# Relative frequencies from a trimmed prime-window mean square

The grid sum is over all integer starts and all reduced residue classes,
with the actual prime block clipped at both ends. The estimate concerns
one arithmetic progression at a time. No prime-pair or source-count
hypothesis occurs in this implication.
-/

namespace PrimeShifts
open Finset Real Filter
open scoped Topology

theorem partner_prescribed_block_of_trimmed_mean_square {ι : Type*} {l : Filter ι}
    (X v : ι → ℝ) (w : ι → ℕ) (β C a B : ℝ)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hC : 1 ≤ C) (ha : 0 < a) (hB : 0 ≤ B)
    (hX : Tendsto X l atTop)
    (h : ∀ᶠ i in l, 1 ≤ v i ∧ v i ≤ a/(2*(1+C*log C)) * partnerIntensityMax (X i) ∧
      PartnerChosenModulus (X i) (v i) (w i) ∧
      partnerTrimmedEnergy (X i) β (w i) ≤
        B * ((w i).totient * (X i)^(3/4:ℝ)) *
          exp (-(a * partnerDecayScale (X i) (v i)))) :
    ∀ z : ℝ, 0 < z → Tendsto (fun i =>
      partnerFailure (partnerBlock (X i)) (partnerProgressionPool (X i) β (w i))
        ⌈v i / partnerBaseRate (log (X i)) (w i)⌉₊ C (v i) z) l (𝓝 0) := by
  let D := 1+C*log C
  have hd : 0 < D := by
    have := log_nonneg hC
    have := zero_lt_one.trans_le hC
    unfold D
    positivity
  have ht : Tendsto (fun i => 4*B / log (X i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp hX)
  refine partner_prescribed_block_of_window_misses X v _ w β C (a/(2*D))
    hβ hβ' hC (by positivity) hX ht ?_
  filter_upwards [h,hX.eventually (partner_window_decay a D ha hd),
    hX.eventually (eventually_gt_atTop 1)] with i hi hdec hx
  obtain ⟨hv,hv',hw,he⟩ := hi
  have hl := log_pos hx
  have hx' := zero_lt_one.trans hx
  have hu := partner_window_misses_le (X i) β (w i) hl
  have hj := hdec (v i) hv hv'
  refine ⟨hv,hv',hw,by positivity,?_⟩
  have h₁ := hu.trans (mul_le_mul_of_nonneg_left he (by positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hl.le) hl.le).trans ?_
  let y := ((w i).totient:ℝ) * (X i)^(3/4:ℝ)
  have hy : 0 ≤ y := by unfold y; positivity
  have h₂ := mul_le_mul_of_nonneg_left hj (show 0 ≤ 4*B*y by positivity)
  unfold y D at h₂
  linarith only [h₂]

end PrimeShifts
