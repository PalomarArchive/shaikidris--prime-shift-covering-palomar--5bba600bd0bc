module
public import EulerPrimorialTotient
public import PNTPrimorialRatio
@[expose] public section

/-! # Sharp Mertens-scale bound for the one-shift singular product -/

namespace PrimeShifts

open Filter Finset Real Asymptotics
open scoped Topology

theorem constantShiftValues_card (a : ℤ) :
    (shiftValues (fun _ : Fin 2 => a)).card = 1 := by
  have he : shiftValues (fun _ : Fin 2 => a) = {a} := by ext z; simp [shiftValues,eq_comm]
  rw [he,card_singleton]

private theorem oneShift_singularPrimeFactor_mask_le (a : ℤ) {p : ℕ} (hp : p.Prime) :
    ‖singularPrimeFactor 2 (fun _ => a) p‖ ≤ (1-1/(p:ℝ))⁻¹ := by
  let r := (occupiedNonzeroResidues (fun _ : Fin 2 => a) p).card
  have hr : r ≤ 1 := by
    unfold r occupiedNonzeroResidues
    exact (card_le_card (erase_subset _ _)).trans_eq (constantShiftValues_card _)
  have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : 0 < (p:ℝ) := by linarith
  have hg : 0 < (1-1/(p:ℝ)) := sub_pos.mpr ((div_lt_one hp₀).mpr (by linarith))
  have hlow : 0 ≤ 1-((r:ℝ)+1)/(p:ℝ) := by
    apply sub_nonneg.mpr ((div_le_one hp₀).mpr ?_)
    have hrCast : (r:ℝ) ≤ 1 := by exact_mod_cast hr
    linarith
  have hCast : singularPrimeFactor 2 (fun _ => a) p =
      (( (1-((r:ℝ)+1)/(p:ℝ)) / (1-1/(p:ℝ))^2 : ℝ) : ℂ) := by
    unfold singularPrimeFactor
    rw [ite_eq_left hp,constantShiftValues_card]
    push_cast
    rfl
  rw [hCast,Complex.norm_real,Real.norm_of_nonneg (div_nonneg hlow (sq_nonneg _))]
  have hNum : 1-((r:ℝ)+1)/(p:ℝ) ≤ 1-1/(p:ℝ) := by
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) r]) hp₀.le
  calc
    _ ≤ (1-1/(p:ℝ))/(1-1/(p:ℝ))^2 := div_le_div_of_nonneg_right hNum (sq_nonneg _)
    _ = _ := by field_simp [hg.ne']

/-- Replacing the local factors through the primorial cutoff by the
reciprocal comparison factors only increases the norm. The already checked
exceptional-factor estimate controls all remaining primes uniformly. -/
theorem oneShift_singularProduct_primorial_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a D : ℤ) (K : ℕ),
      a ≠ 0 → 1 ≤ D → |a| ≤ D → 3 ≤ K → log (2*(D:ℝ)) ≤ 4*K →
      ‖∏' p : ℕ, singularPrimeFactor 2 (fun _ => a) p‖ ≤
        ((primorial K:ℝ)/(primorial K).totient)*(1+C/log K) := by
  classical
  obtain ⟨C,hC,hTail⟩ := singular_tail_product_reciprocal_log 2 4 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro a D K ha hD haD hK hScale
  let S := primeCutoff K
  let u (p : ℕ) := singularPrimeFactor 2 (fun _ => a) p
  let f (p : ℕ) := if p ∈ S then u p else 1
  let g (p : ℕ) := if p ∈ S then (1:ℂ) else u p
  have hf : Multipliable f := by
    apply multipliable_of_hasFiniteMulSupport
    refine (finite_toSet S).subset fun p hp => ?_
    change p ∈ S
    by_contra hn
    exact hp (by simp [f,hn])
  have hsum : Summable (fun p => ‖u p-1‖) := by
    unfold u
    rw [← paperPrimeFactor_zero_eq_singular]
    exact paperPrimeFactor_summable_deviation 2 (fun _ => a) (fun _ => 0) (fun _ => ha) (by simp)
  have hg : Multipliable g :=
    multipliable_finite_override u (fun _ => 1) S hsum
  have hu : u = fun p => f p*g p := by
    funext p
    by_cases hp : p ∈ S <;> simp [f,g,hp]
  rw [show (fun p : ℕ => singularPrimeFactor 2 (fun _ => a) p) = u from rfl,hu,hf.tprod_mul hg,norm_mul]
  have hF : ‖∏' p : ℕ, f p‖ ≤ (primorial K:ℝ)/(primorial K).totient := by
    have hProd : (∏' p : ℕ, f p) = ∏ p ∈ S, u p := by
      rw [tprod_eq_prod (s := S)]
      · exact prod_congr rfl (fun p hp => ite_eq_left hp)
      · intro p hp
        exact ite_eq_right hp
    rw [hProd,norm_prod]
    calc
      _ ≤ ∏ p ∈ S, (1-1/(p:ℝ))⁻¹ := prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun p hp => oneShift_singularPrimeFactor_mask_le a (mem_filter.mp hp).2)
      _ = _ := by
        have hRatio := primorialDensityRatio_eq_totient K
        unfold primorialDensityRatio at hRatio
        have hCast : (∏ p ∈ S, (((1-1/(p:ℝ))⁻¹:ℝ):ℂ)) =
            (((primorial K:ℝ)/(primorial K).totient:ℝ):ℂ) := by
          push_cast
          exact hRatio
        exact_mod_cast hCast
  have hGeq : g = singularTailFactor 2 (fun _ => a) K := by
    funext p
    by_cases hp : p.Prime <;> by_cases hpk : p ≤ K <;>
      simp [g,u,S,primeCutoff,singularTailFactor,singularPrimeFactor,hp,hpk]
  have hG : ‖∏' p : ℕ, g p‖ ≤ 1+C/log K := by
    rw [hGeq]
    have h := hTail (fun _ : Fin 2 => a) D K (fun _ => ha) hD (fun _ => haD) hK hScale
    have hb := norm_add_le ((∏' p : ℕ, singularTailFactor 2 (fun _ => a) K p)-1) 1
    rw [sub_add_cancel,norm_one] at hb
    exact hb.trans ((add_le_add_left h 1).trans_eq (add_comm _ _))
  exact mul_le_mul hF hG (norm_nonneg _) (by positivity)


/-- The one-shift zero-frequency product has the sharp uniform upper
constant on all shifts of magnitude through the source height. -/
theorem oneShift_singularProduct_mertens_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ a : ℤ, a ≠ 0 → (a.natAbs:ℝ) ≤ X →
      ‖∏' p : ℕ, singularPrimeFactor 2 (fun _ => a) p‖ ≤
        (exp eulerMascheroniConstant+ε)*log (log X) := by
  obtain ⟨C,hC,hBase⟩ := oneShift_singularProduct_primorial_upper
  let K (X : ℝ) := ⌊log X⌋₊
  let W (X : ℝ) := primorial (K X)
  let M (X : ℝ) := ((W X:ℝ)/(W X).totient)/(log (log X))
  have hExp : Tendsto (fun X : ℝ => exp (-eulerMascheroniConstant)*exp (Mertens.E₃ (log X)))
      atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
    have he := (isLittleO_one_iff ℝ).mp Mertens.E₃.bound'
    simpa only [Function.comp_def,exp_zero,mul_one] using
      (he.rexp.const_mul (exp (-eulerMascheroniConstant))).comp tendsto_log_atTop
  have hM : Tendsto M atTop (𝓝 (exp eulerMascheroniConstant)) := by
    have hh := hExp.inv₀ (exp_ne_zero _)
    rw [← exp_neg,neg_neg] at hh
    refine hh.congr' ?_
    filter_upwards [tendsto_log_atTop.eventually_gt_atTop (1:ℝ)] with X hX
    have ha : 0 < log (log X) := log_pos hX
    have hW : (0:ℝ) < W X := by exact_mod_cast primorial_pos (K X)
    have hφ : (0:ℝ) < (W X).totient := by exact_mod_cast Nat.totient_pos.mpr (primorial_pos (K X))
    have hm := primorial_totient_div_mertens (log X) hX
    have heq := congrArg (· * log (log X)) hm
    rw [div_mul_cancel₀ _ ha.ne'] at heq
    change (exp (-eulerMascheroniConstant)*exp (Mertens.E₃ (log X)))⁻¹ = M X
    rw [← heq]
    dsimp [M,W,K] at *
    field_simp [hW.ne',hφ.ne',ha.ne'] <;> ring
  have hKt : Tendsto K atTop atTop := tendsto_nat_floor_atTop.comp tendsto_log_atTop
  have hlogKt := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hKt
  have hTail : Tendsto (fun X => 1+C/log (K X)) atTop (𝓝 1) := by
    have hh : Tendsto (fun X => C/log (K X)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlogKt
    simpa [add_comm] using hh.add_const 1
  have hLim := (hM.mul hTail).eventually
    (eventually_lt_nhds (show exp eulerMascheroniConstant*1 < exp eulerMascheroniConstant+ε by
      rw [mul_one]; linarith))
  filter_upwards [hLim,hKt.eventually_ge_atTop 3,tendsto_log_atTop.eventually_gt_atTop 3,
    eventually_gt_atTop (1:ℝ)] with X hLim hK hL hX a ha haX
  let D : ℤ := (⌊X⌋₊:ℤ)
  have hD : 1 ≤ D := by
    change (1:ℤ) ≤ ((⌊X⌋₊:ℕ):ℤ)
    have hf : ((1:ℕ):ℝ) ≤ X := by simpa only [Nat.cast_one] using hX.le
    exact_mod_cast (Nat.le_floor hf : 1 ≤ ⌊X⌋₊)
  have haD : |a| ≤ D := by
    have hh : a.natAbs ≤ ⌊X⌋₊ := Nat.le_floor haX
    rw [← Int.natCast_natAbs]
    change ((a.natAbs:ℕ):ℤ) ≤ ((⌊X⌋₊:ℕ):ℤ)
    exact_mod_cast hh
  have hD₀ : 0 < (D:ℝ) := by exact_mod_cast (lt_of_lt_of_le Int.zero_lt_one hD)
  have hD' : (D:ℝ) ≤ X := by simpa [D] using Nat.floor_le (by linarith : 0 ≤ X)
  have hK' : log X < (K X:ℝ)+1 := Nat.lt_floor_add_one _
  have hScale : log (2*(D:ℝ)) ≤ 4*(K X:ℝ) := by
    rw [log_mul (by norm_num) hD₀.ne']
    have hLog := log_le_log hD₀ hD'
    have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hk₂ : (3:ℝ) ≤ K X := by exact_mod_cast hK
    linarith
  have hA : 0 < log (log X) := log_pos (by linarith)
  apply (hBase a D (K X) ha hD haD hK hScale).trans
  apply le_of_lt
  have hh : M X*(1+C/log (K X)) < exp eulerMascheroniConstant+ε := hLim
  have hForm : M X*(1+C/log (K X)) =
      (((primorial (K X):ℝ)/(primorial (K X)).totient)*(1+C/log (K X)))/log (log X) := by
    dsimp [M,W]
    ring
  rw [hForm] at hh
  exact (div_lt_iff₀ hA).mp hh

end PrimeShifts
