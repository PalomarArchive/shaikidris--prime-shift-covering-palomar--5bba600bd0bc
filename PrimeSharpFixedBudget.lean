module
public import PrimeSharpShiftEstimate
public import PrimeFixedBudgetComposite

@[expose] public section

/-! # Sharp composite-source lower bound for the fixed shift budget -/

namespace PrimeShifts

open Filter Finset Real
open scoped Topology

private theorem threeQuarter_prime_mass_normalized (hSource : ThreeQuarterPrimeProgressionSaving) :
    Tendsto (fun L : ℝ => ((primesInBlock (exp L) (exp (3/4*L))).card:ℝ)*L/exp (3/4*L))
      atTop (𝓝 1) := by
  let P (L : ℝ) := primesInBlock (exp L) (exp (3/4*L))
  let Y (L : ℝ) := exp (3/4*L)
  let M (L : ℝ) := (∑ p ∈ P L, log p)/Y L
  have hOne : Tendsto (fun L : ℝ => 1/(2*L)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  have hDiff : Tendsto (fun L => M L - 1) atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ hOne
    filter_upwards [hSource (1/8) (by norm_num) (by norm_num) 1,
      eventually_gt_atTop (1:ℝ)] with L hSave hL
    have hN : 1 ≤ paperCorrelationCutoff (1/8) L :=
      Nat.one_le_ceil_iff.mpr (exp_pos _)
    have hb := (modulus_one_error_le_squarefree_sum (P L) (Y L) _ hN).trans hSave
    have hY : 0 < Y L := exp_pos _
    have he : logPrimeResidue (P L) 1 0 = ∑ p ∈ P L, log p := by simp [logPrimeResidue,Nat.mod_one]
    rw [he] at hb
    have hNorm : ‖M L - 1‖ = |(∑ p ∈ P L, log p)-Y L|/Y L := by
      rw [Real.norm_eq_abs,show M L-1 = ((∑ p ∈ P L, log p)-Y L)/Y L by
        dsimp [M]; field_simp [hY.ne'],abs_div,abs_of_pos hY]
    rw [hNorm]
    calc
      _ ≤ (Y L/(2*L)^1)/Y L := div_le_div_of_nonneg_right hb hY.le
      _ = _ := by rw [pow_one]; field_simp [hY.ne',show L ≠ 0 by linarith]
  have hM : Tendsto M atTop (𝓝 1) := by
    convert hDiff.add_const 1 using 1 <;> simp
  have hExtra : Tendsto (fun L : ℝ => log 2 / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hLow : Tendsto (fun L => M L/(1+log 2/L)) atTop (𝓝 1) := by
    change Tendsto (M / (fun L : ℝ => 1+log 2/L)) atTop (𝓝 1)
    simpa only [add_zero,div_one] using hM.div (hExtra.const_add 1) (by norm_num)
  change Tendsto (fun L => ((P L).card:ℝ)*L/Y L) atTop (𝓝 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hM ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    have hL₀ : 0 < L := by linarith
    have hY₀ : 0 < Y L := exp_pos _
    have hY' : Y L ≤ exp L := exp_le_exp.mpr (by linarith)
    have hLog2 : 0 ≤ log 2 := log_nonneg (by norm_num)
    have hu : (∑ p ∈ P L, log p) ≤ ((P L).card:ℝ)*(L+log 2) := by
      calc
        _ ≤ ∑ _p ∈ P L, (L+log 2) := by
          apply sum_le_sum
          intro p hp
          have hp₀ : (0:ℝ) < p := (exp_pos _).trans_le (exp_block_prime_data L p hp).2.1
          have hp' := (exp_block_prime_data L p hp).2.2
          refine (log_le_log hp₀ (show (p:ℝ) ≤ 2*exp L by linarith)).trans_eq ?_
          rw [log_mul (by norm_num) (exp_ne_zero _),log_exp,add_comm]
        _ = _ := by rw [sum_const,nsmul_eq_mul]
    have hDen : 0 < 1+log 2/L := by positivity
    apply (div_le_iff₀ hDen).mpr
    dsimp [M]
    apply (div_le_iff₀ hY₀).mpr
    have he : ((((P L).card:ℝ)*L/Y L)*(1+log 2/L))*Y L =
        ((P L).card:ℝ)*(L+log 2) := by field_simp [hL₀.ne',hY₀.ne']
    rwa [he]
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    change ((P L).card:ℝ)*L/Y L ≤ (∑ p ∈ P L, log p)/Y L
    apply div_le_div_of_nonneg_right _ (exp_pos _).le
    calc
      _ = ∑ _p ∈ P L, L := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun p hp => by
        have hh := log_le_log (exp_pos L) (exp_block_prime_data L p hp).2.1
        rwa [log_exp] at hh

private theorem power_radius_log_inner (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun L : ℝ => log ((⌊exp (β*L)⌋₊:ℝ)/L)/L) atTop (𝓝 β) := by
  have hExtra : Tendsto (fun L : ℝ => log L/L) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hLog2 : Tendsto (fun L : ℝ => log 2/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hLow := ((hLog2.add hExtra).const_sub β)
  have hHi := hExtra.const_sub β
  have hExp : Tendsto (fun L : ℝ => exp (β*L)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hβ)
  simp only [add_zero,sub_zero] at hLow hHi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hHi ?_ ?_
  · filter_upwards [hExp.eventually_ge_atTop 2,eventually_ge_atTop (1:ℝ)] with L hExp hL
    let D : ℝ := ⌊exp (β*L)⌋₊
    have hL₀ : 0 < L := by linarith
    have hD : exp (β*L)/2 ≤ D := by dsimp [D]; linarith [Nat.lt_floor_add_one (exp (β*L))]
    have h := log_le_log (by positivity : 0 < (exp (β*L)/2)/L)
      (div_le_div_of_nonneg_right hD hL₀.le)
    rw [log_div (by positivity) hL₀.ne',
      log_div (exp_ne_zero _) (by norm_num),log_exp] at h
    have hh := div_le_div_of_nonneg_right h hL₀.le
    convert hh using 1
    field_simp [hL₀.ne']; ring
  · filter_upwards [hExp.eventually_ge_atTop 2,eventually_ge_atTop (1:ℝ)] with L hExp hL
    let D : ℝ := ⌊exp (β*L)⌋₊
    have hL₀ : 0 < L := by linarith
    have hD : 0 < D := by dsimp [D]; linarith [Nat.lt_floor_add_one (exp (β*L))]
    have h := log_le_log (div_pos hD hL₀) (div_le_div_of_nonneg_right
      (Nat.floor_le (exp_pos (β*L)).le) hL₀.le)
    rw [log_div (exp_ne_zero _) hL₀.ne',log_exp] at h
    have hh := div_le_div_of_nonneg_right h hL₀.le
    convert hh using 1
    field_simp [hL₀.ne']

theorem power_radius_log_budget_ratio (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun L : ℝ => log (log ((⌊exp (β*L)⌋₊:ℝ)/L))/log L) atTop (𝓝 1) := by
  have hInner := power_radius_log_inner β hβ
  have hAddend : Tendsto (fun L : ℝ => log (log ((⌊exp (β*L)⌋₊:ℝ)/L)/L)/log L)
      atTop (𝓝 0) := (hInner.log hβ.ne').div_atTop tendsto_log_atTop
  have hLimit := hAddend.const_add 1
  rw [add_zero] at hLimit
  refine hLimit.congr' ?_
  filter_upwards [hInner.eventually (eventually_gt_nhds hβ),eventually_gt_atTop (1:ℝ)] with L hPos hL
  have hLog := (div_pos_iff_of_pos_right (zero_lt_one.trans hL)).mp hPos
  rw [log_div hLog.ne' (zero_lt_one.trans hL).ne',sub_div,div_self (log_pos hL).ne']
  ring

private theorem threeQuarter_fixed_budget_composite_lower_exp
    (hSource : ThreeQuarterPrimeProgressionSaving) {β C : ℝ}
    (hβ : 0 < β) (hβ₁ : β ≤ 1) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop,
      let X := exp L
      let Y := exp (3/4*L)
      let D : ℝ := ⌊exp (β*L)⌋₊
      let G := log (log (D/L))
      ∀ H : Finset ℤ, AdmissibleShifts D H → H.card ≤ ⌊C*L/G⌋₊ →
        1-8*exp eulerMascheroniConstant*C-ε ≤
          ((compositeTargetSources (primesInBlock X Y) H).card:ℝ)/(primesInBlock X Y).card := by
  let P (L : ℝ) := primesInBlock (exp L) (exp (3/4*L))
  let Y (L : ℝ) := exp (3/4*L)
  let D (L : ℝ) : ℝ := ⌊exp (β*L)⌋₊
  let G (L : ℝ) := log (log (D L/L))
  let A (L : ℝ) := log L
  let S (L : ℝ) := ((P L).card:ℝ)*L/Y L
  let c := 8*exp eulerMascheroniConstant
  let δ := ε/(2*C)
  let rate (L : ℝ) := ((c+δ)*(Y L*A L/L^2))/(P L).card
  let bound (L : ℝ) := C*(A L/G L)*((c+δ)/S L)+C*((L^2/Y L)/(G L*S L))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hP := threeQuarter_prime_mass_normalized hSource
  have hS : Tendsto S atTop (𝓝 1) := hP
  have hRatio : Tendsto (fun L => G L/A L) atTop (𝓝 1) := power_radius_log_budget_ratio β hβ
  have hGRatio : Tendsto (fun L => A L/G L) atTop (𝓝 1) := by
    simpa only [inv_one,inv_div] using hRatio.inv₀ one_ne_zero
  have hGe : ∀ᶠ L : ℝ in atTop, 1 ≤ G L := by
    filter_upwards [hRatio.eventually (eventually_gt_nhds (show (1/2:ℝ)<1 by norm_num)),
      tendsto_log_atTop.eventually_ge_atTop 2] with L hR hL
    have hL' : 0 < A L := by dsimp [A]; linarith
    have hh := (lt_div_iff₀ hL').mp hR
    dsimp [A] at hh
    linarith
  have hSpos : ∀ᶠ L : ℝ in atTop, 1/2 < S L :=
    hS.eventually (eventually_gt_nhds (by norm_num))
  have hExp : Tendsto (fun L : ℝ => L^2/Y L) atTop (𝓝 0) := by
    apply (pow_mul_exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ)<3/4) 2).congr
    intro L
    simp [Y,exp_neg,div_eq_mul_inv]
  have hRem : Tendsto (fun L => (L^2/Y L)/(G L*S L)) atTop (𝓝 0) := by
    have hSmall := hExp.const_mul 2
    rw [mul_zero] at hSmall
    apply squeeze_zero_norm' ?_ hSmall
    filter_upwards [hGe,hSpos] with L hG hP
    have hy : 0 ≤ L^2/Y L := by positivity
    have hpos : 0 < G L*S L := mul_pos (by linarith) (by linarith)
    have hDen : (1/2:ℝ) ≤ G L*S L := by nlinarith [mul_nonneg (by linarith : 0 ≤ S L) (sub_nonneg.mpr hG)]
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hy hpos.le)]
    exact (div_le_iff₀ hpos).mpr (by nlinarith [mul_le_mul_of_nonneg_left hDen hy])
  have hBound : Tendsto bound atTop (𝓝 (C*(c+δ))) := by
    have h₁ := (hGRatio.const_mul C).mul
      (tendsto_const_nhds.div hS one_ne_zero :
        Tendsto (fun L => (c+δ)/S L) atTop (𝓝 ((c+δ)/1)))
    simpa only [bound,div_one,mul_one,mul_zero,add_zero,Pi.div_apply] using h₁.add (hRem.const_mul C)
  have hLimit : C*(c+δ) < c*C+ε := by
    have he : C*δ=ε/2 := by dsimp [δ]; field_simp [hC.ne']
    nlinarith
  filter_upwards [hBound.eventually (eventually_lt_nhds hLimit),hSpos,hGe,
    threeQuarter_oneShift_sharp_upper hSource δ hδ,
    tendsto_log_atTop.eventually_ge_atTop 1,eventually_ge_atTop (1:ℝ)]
    with L hBound hSpos hG hHit hA hL
  let k := ⌊C*L/G L⌋₊
  change ∀ H : Finset ℤ, AdmissibleShifts (D L) H → H.card ≤ k →
    1-c*C-ε ≤ ((compositeTargetSources (P L) H).card:ℝ)/(P L).card
  intro H hH hk
  have hL₀ : 0 < L := by linarith
  have hY₀ : 0 < Y L := exp_pos _
  have hG₀ : 0 < G L := by linarith
  have hP₀ : (0:ℝ) < (P L).card := by
    have hS₀ : 0 < S L := by linarith
    dsimp [S] at hS₀
    exact pos_of_mul_pos_left ((div_pos_iff_of_pos_right hY₀).mp hS₀) hL₀.le
  have hD : D L ≤ exp L := (Nat.floor_le (exp_pos _).le).trans
    (exp_le_exp.mpr (by nlinarith))
  have hRate₀ : 0 ≤ rate L := by dsimp [rate,c,A]; positivity
  have hHit' (a : ℤ) (ha : a ∈ H) :
      ((coveredPrimes (exp L) (Y L) {a}).card:ℝ) ≤ rate L*(P L).card := by
    have hAbs : (a.natAbs:ℝ) ≤ exp L := by
      have he : (a.natAbs:ℝ) = |(a:ℝ)| := by
        rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
      exact he.trans_le (((hH a ha).2).trans hD)
    simpa only [rate,div_mul_cancel₀ _ hP₀.ne'] using hHit a (hH a ha).1 hAbs
  have hCom := composite_fraction_ge_one_sub_budget_mul (exp L) (Y L) (D L) (rate L)
    H k hD hH hk hP₀ hRate₀ hHit'
  have hk' : (k:ℝ) ≤ C*L/G L := Nat.floor_le (by positivity)
  have hBudget : (k:ℝ)*rate L+(k:ℝ)/(P L).card ≤ bound L := by
    calc
      _ ≤ (C*L/G L)*rate L+(C*L/G L)/(P L).card :=
        add_le_add (mul_le_mul_of_nonneg_right hk' hRate₀) (div_le_div_of_nonneg_right hk' hP₀.le)
      _ = _ := by
        dsimp [rate,bound,S]
        field_simp [hL₀.ne',hG₀.ne',hP₀.ne',hY₀.ne']
  exact (show 1-c*C-ε ≤ 1-(k:ℝ)*rate L-(k:ℝ)/(P L).card by linarith only [hBudget,hBound]).trans hCom

/-- The fixed-power instance of the exact budget in (3.1) has missed
composite fraction at least `1 - 8 exp(γ) C - o(1)` on every
sufficiently large prescribed three-quarter block. -/
theorem threeQuarter_fixed_budget_composite_lower_of_progression
    (hSource : ThreeQuarterPrimeProgressionSaving) {β C : ℝ}
    (hβ : 0 < β) (hβ₁ : β ≤ 1) (hC : 0 < C) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      let Y := X^(3/4:ℝ)
      let D : ℝ := ⌊X^β⌋₊
      let G := log (log (D/log X))
      ∀ H : Finset ℤ, AdmissibleShifts D H → H.card ≤ ⌊C*log X/G⌋₊ →
        1-8*exp eulerMascheroniConstant*C-ε ≤
          ((compositeTargetSources (primesInBlock X Y) H).card:ℝ)/(primesInBlock X Y).card := by
  intro ε hε
  filter_upwards [tendsto_log_atTop.eventually
    (threeQuarter_fixed_budget_composite_lower_exp hSource hβ hβ₁ hC ε hε),
    eventually_gt_atTop (0:ℝ)] with X hh hX
  have hExp (s : ℝ) : exp (s*log X) = X^s := by rw [rpow_def_of_pos hX,mul_comm]
  simpa only [exp_log hX,hExp] using hh

/-- Below the stated reciprocal constant, the explicit lower bound
in the fixed-budget consequence is positive. -/
theorem threeQuarter_fixed_budget_explicit_positive_of_progression
    (hSource : ThreeQuarterPrimeProgressionSaving) {β C : ℝ}
    (hβ : 0 < β) (hβ₁ : β ≤ 1) (hC : 0 < C)
    (hSmall : C < 1/(8*exp eulerMascheroniConstant)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop,
      let Y := X^(3/4:ℝ)
      let D : ℝ := ⌊X^β⌋₊
      let G := log (log (D/log X))
      ∀ H : Finset ℤ, AdmissibleShifts D H → H.card ≤ ⌊C*log X/G⌋₊ →
        δ ≤ ((compositeTargetSources (primesInBlock X Y) H).card:ℝ)/(primesInBlock X Y).card := by
  have h₁ : 8*exp eulerMascheroniConstant*C < 1 := by
    have hm := (lt_div_iff₀ (by positivity : 0 < 8*exp eulerMascheroniConstant)).mp hSmall
    nlinarith only [hm]
  let δ := (1-8*exp eulerMascheroniConstant*C)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨δ,hδ,?_⟩
  filter_upwards [threeQuarter_fixed_budget_composite_lower_of_progression hSource hβ hβ₁ hC δ hδ]
    with X hX
  dsimp only
  intro H hH hBudget
  exact (show δ ≤ 1-8*exp eulerMascheroniConstant*C-δ by dsimp [δ]; linarith).trans
    (hX H hH hBudget)

end PrimeShifts
