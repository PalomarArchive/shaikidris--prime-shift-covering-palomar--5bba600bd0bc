module
public import PartnerUniformCosts
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

/-!
# The cube-root intensity scale

For L = log X the bounds v³ log L ≤ Λ L and b L ≤ Γ log L
give v² b → 0 uniformly. A lower bound b L ≥ 1 suffices to
control v/L, hence also the smallest Poisson target.
-/

namespace PrimeShifts
open Real Filter Finset
open scoped Topology
variable {ι : Type*} {l : Filter ι}

theorem partner_intensity_limits (L b v : ι → ℝ) (Λ Γ : ℝ)
    (hL : Tendsto L l atTop)
    (h : ∀ᶠ x in l, 1 ≤ v x ∧ 1 ≤ b x*L x ∧ b x*L x ≤ Γ*log (L x) ∧
      v x ^ 3 * log (L x) ≤ Λ*L x) :
    Tendsto b l (𝓝 0) ∧ Tendsto (fun x => (v x)^2*b x) l (𝓝 0) ∧
      Tendsto (fun x => v x/L x) l (𝓝 0) := by
  have hh : ∀ᶠ x in l, 1 < L x ∧ 1 ≤ v x ∧ 0 < b x ∧ 1 ≤ b x*L x ∧
      b x*L x ≤ Γ*log (L x) ∧ v x^3*log (L x) ≤ Λ*L x := by
    filter_upwards [h,hL.eventually (eventually_gt_atTop 1)] with x hx hx'
    exact ⟨hx',hx.1,pos_of_mul_pos_left (zero_lt_one.trans_le hx.2.1)
      (by linarith),hx.2⟩
  have hl : Tendsto (fun x => log (L x)/L x) l (𝓝 0) :=
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hL
  have hb : Tendsto b l (𝓝 0) := by
    have ht := hl.const_mul Γ
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (hh.mono fun _ hx => hx.2.2.1.le) ?_
    filter_upwards [hh] with x hx
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (by linarith [hx.1])).mpr hx.2.2.2.2.1
  have hcost : Tendsto (fun x => (v x)^2*b x) l (𝓝 0) := by
    have ht := hb.const_mul ((Γ*Λ)^2)
    rw [mul_zero] at ht
    apply tendsto_order.mpr
    constructor
    · intro z hz
      filter_upwards [hh] with x hx
      exact hz.trans_le (mul_nonneg (sq_nonneg _) hx.2.2.1.le)
    intro z hz
    filter_upwards [hh,ht.eventually (gt_mem_nhds (show 0 < z^3 by positivity))] with x hx he
    obtain ⟨hl',hv,hb',hlo,hup,hv'⟩ := hx
    have hl0 : 0 < L x := by linarith
    have hv0 : 0 < v x := by linarith
    have hg : 0 ≤ Γ := (pos_of_mul_pos_left (by linarith : 0 < Γ*log (L x)) (log_pos hl').le).le
    have hmul : v x ^ 3 * b x ≤ Γ*Λ := by
      apply le_of_mul_le_mul_right _ hl0
      linarith only [mul_le_mul_of_nonneg_left hup (show 0 ≤ v x ^ 3 by positivity),
        mul_le_mul_of_nonneg_left hv' hg]
    apply (pow_lt_pow_iff_left₀ (by positivity) hz.le (by decide : (3:ℕ) ≠ 0)).mp
    refine lt_of_le_of_lt ?_ he
    calc
      _ = (v x ^ 3 * b x)^2 * b x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmul 2) hb'.le
  refine ⟨hb,hcost,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcost ?_ ?_⟩
  · filter_upwards [hh] with x hx
    exact div_nonneg (by linarith [hx.2.1]) (by linarith [hx.1])
  filter_upwards [hh] with x hx
  obtain ⟨hl',hv,hb',hlo,_⟩ := hx
  apply (div_le_iff₀ (by linarith : 0 < L x)).mpr
  nlinarith only [show v x ≤ v x ^ 2 by nlinarith,
    mul_le_mul_of_nonneg_left hlo (sq_nonneg (v x))]

theorem partner_rare_limit (P : ι → Finset ℕ) (L v : ι → ℝ) (C : ℝ)
    (hC : 1 ≤ C) (hL : Tendsto L l atTop)
    (hv : Tendsto (fun x => v x/L x) l (𝓝 0))
    (h : ∀ᶠ x in l, 1 ≤ v x ∧ exp (L x/2) ≤ (P x).card) :
    Tendsto (fun x => ((partnerFrequencies C (v x)).card:ℝ) /
      ((P x).card * exp (-((1+C*log C)*v x)))) l (𝓝 0) := by
  have ht := hv.const_mul (C+1+(1+C*log C))
  rw [mul_zero] at ht
  have hz := tendsto_exp_neg_atTop_nhds_zero.comp (hL.atTop_div_const (by norm_num : (0:ℝ)<4))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun x => by positivity) ?_
  filter_upwards [h,hL.eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with x hx hl hh
  rw [← mul_div_assoc, div_lt_iff₀ hl] at hh
  have hc : 0 < C := by linarith
  have hv0 : 0 < v x := by linarith [hx.1]
  have hp : 0 < ((P x).card:ℝ) := (exp_pos _).trans_le hx.2
  change _ ≤ exp (-(L x/4))
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (C+1)*v x := by
      rw [partnerFrequencies, card_range, Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le (mul_pos hc hv0).le,hx.1]
    _ ≤ exp ((C+1)*v x) := by linarith [add_one_le_exp ((C+1)*v x)]
    _ ≤ exp (-(L x/4)) * (exp (L x/2) * exp (-((1+C*log C)*v x))) := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      linarith only [hh]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx.2 (exp_pos _).le) (exp_pos _).le

end PrimeShifts
