module
public import PrimeQuantitativeSelectedLaw

@[expose] public section

/-! # The two sample-size normalizations in the partner law -/

namespace PrimeShifts

open Filter Real Asymptotics
open scoped Topology

/-- The literal rounded sample size at the selected modulus. -/
noncomputable def quantitativePartnerSampleSize (X v : ℝ) : ℕ :=
  ⌈v/partnerBaseRate (log X) (quantitativeSelectedModulus X v)⌉₊

private theorem quantitative_log_log_intensity_admissible (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, 1 ≤ log (log X) ∧ log (log X) ≤ c*partnerIntensityMax X := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop (1:ℝ)),
    partner_intensity_dominates (1/c) (by positivity)] with X h₁ h₂
  refine ⟨h₁,?_⟩
  have hh : log (log X)/c ≤ partnerIntensityMax X := by
    calc
      _ = (1/c)*log (log X) := by ring
      _ ≤ _ := h₂
  exact ((div_le_iff₀ hc).mp hh).trans_eq (mul_comm _ _)

private theorem quantitative_budget_log_ratio_of_small_log_intensity (v : ℝ → ℝ)
    (hv : ∀ᶠ X : ℝ in atTop, 0 < v X)
    (hv' : Tendsto (fun X : ℝ => log (v X)/log (log X)) atTop (𝓝 0)) :
    Tendsto (fun X : ℝ => quantitativeLogBudgetScale X (v X)/log (log X)) atTop (𝓝 1) := by
  have ht := hv'.const_sub 1
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [hv,tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))] with X hv hx
  unfold quantitativeLogBudgetScale
  rw [log_div (by linarith : log X ≠ 0) hv.ne',sub_div,div_self (log_pos hx).ne']

/-- At intensity `log log X`, the sample size divided by `log X`
tends to the exact coefficient `exp (-γ)` in (3.3). -/
theorem quantitative_partner_log_log_sample_limit :
    Tendsto (fun X : ℝ => (quantitativePartnerSampleSize X (log (log X)):ℝ)/log X)
      atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  let v (X : ℝ) := log (log X)
  let w (X : ℝ) := quantitativeSelectedModulus X (v X)
  have hr := quantitative_log_log_intensity_admissible 1 zero_lt_one
  have hw : ∀ᶠ X : ℝ in atTop, QuantitativeLargestPrimorial (quantitativePrimorialExponent X (v X)) (w X) := by
    filter_upwards [hr,tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))] with X hr hx
    exact quantitativeSelectedModulus_spec hx hr.1
  have hD := quantitative_budget_log_ratio_of_small_log_intensity v
    (hr.mono (fun _ h => zero_lt_one.trans_le h.1))
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_log_atTop.comp tendsto_log_atTop))
  have hh := (quantitative_partner_sample_size_limit id v w 1 zero_lt_one tendsto_id hr hw).div
    hD (by norm_num)
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [hr,quantitative_cutoff_log_error 1 1 zero_lt_one zero_lt_one,
    tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))] with X hr hLog hx
  have h := hLog (v X) hr.1 hr.2
  have hD₀ := h.1.trans_le h.2.1
  have hA := log_pos hx
  have hL : 0 < log X := by linarith
  let K := (quantitativePartnerSampleSize X (v X):ℝ)
  change (K*(quantitativeLogBudgetScale X (v X)/(log X*v X)))/
    (quantitativeLogBudgetScale X (v X)/log (log X)) = K/log X
  change (K*(quantitativeLogBudgetScale X (v X)/(log X*v X)))/
    (quantitativeLogBudgetScale X (v X)/v X) = K/log X
  have hv₀ : 0 < v X := hA
  field_simp [hD₀.ne',hv₀.ne',hL.ne']

/-- At a fixed intensity, the sample size times `log log X / log X`
has the coefficient `v exp (-γ)`. -/
theorem quantitative_partner_fixed_sample_limit (v : ℝ) (hv : 1 ≤ v) :
    Tendsto (fun X : ℝ => (quantitativePartnerSampleSize X v:ℝ)*log (log X)/log X)
      atTop (𝓝 (exp (-eulerMascheroniConstant)*v)) := by
  let V (_ : ℝ) := v
  let w (X : ℝ) := quantitativeSelectedModulus X v
  have hr : ∀ᶠ X : ℝ in atTop, 1 ≤ V X ∧ V X ≤ 1*partnerIntensityMax X := by
    filter_upwards [quantitative_log_log_intensity_admissible 1 zero_lt_one,
      (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop v)] with X hA hvA
    exact ⟨hv,hvA.trans hA.2⟩
  have hw : ∀ᶠ X : ℝ in atTop, QuantitativeLargestPrimorial (quantitativePrimorialExponent X (V X)) (w X) := by
    filter_upwards [tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))] with X hx
    exact quantitativeSelectedModulus_spec hx hv
  have hv₀ := zero_lt_one.trans_le hv
  have hV₀ : Tendsto (fun X : ℝ => log v/log (log X)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_log_atTop)
  have hD := quantitative_budget_log_ratio_of_small_log_intensity V
    (Eventually.of_forall (fun _ => hv₀)) hV₀
  have hh := ((quantitative_partner_sample_size_limit id V w 1 zero_lt_one tendsto_id hr hw).div
    hD (by norm_num)).mul_const v
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [hr,quantitative_cutoff_log_error 1 1 zero_lt_one zero_lt_one,
    tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))] with X hr hLog hx
  have h := hLog v hr.1 hr.2
  have hD₀ := h.1.trans_le h.2.1
  have hA := log_pos hx
  have hL : 0 < log X := by linarith
  let K := (quantitativePartnerSampleSize X v:ℝ)
  change ((K*(quantitativeLogBudgetScale X v/(log X*v)))/
    (quantitativeLogBudgetScale X v/log (log X)))*v = K*log (log X)/log X
  field_simp [hD₀.ne',hA.ne',hL.ne',hv₀.ne']

/-- At intensity `exp γ`, the sample size is asymptotic to `L/A`. -/
theorem quantitative_partner_euler_sample_limit :
    Tendsto (fun X : ℝ => (quantitativePartnerSampleSize X (exp eulerMascheroniConstant):ℝ)*
      log (log X)/log X) atTop (𝓝 1) := by
  have he : 1 ≤ exp eulerMascheroniConstant := one_le_exp (by linarith [one_half_lt_eulerMascheroniConstant])
  have h := quantitative_partner_fixed_sample_limit _ he
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  exact h

/-- The advertised `β = 0.3701`, `v = log log X` example of (3.2), with
its exact `1/log X` miss bound and arbitrary slack in the coefficient. -/
theorem three_quarter_quantitative_log_log_coverage_of_selected_energy {a B : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B)
    (hEnergy : QuantitativeSelectedEnergy (3701/10000) a B)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ,
      AdmissibleShifts (⌊X^(3701/10000:ℝ)⌋₊:ℝ) H ∧ (∀ j ∈ H, 0 < j) ∧
      (H.card:ℝ) ≤ (exp (-eulerMascheroniConstant)+η)*log X ∧
      inBlockMissFraction X (X^(3/4:ℝ)) H ≤ 1/log X := by
  let k := exp (-eulerMascheroniConstant)
  let v (X : ℝ) := log (log X)
  have hv : Tendsto v atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop
  obtain ⟨scale,hscale,hMain⟩ := three_quarter_quantitative_budget_of_selected_energy
    (by norm_num : (37/100:ℝ)<3701/10000) (by norm_num) ha hB hEnergy
  have hr := quantitative_log_log_intensity_admissible scale hscale
  have hMain' := hMain v hv (hr.mono (fun _ h => h.2)) (η/2) (by positivity)
  have hD := quantitative_budget_log_ratio_of_small_log_intensity v
    (hr.mono (fun _ h => zero_lt_one.trans_le h.1))
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_log_atTop.comp tendsto_log_atTop))
  have hk : 0 < k := exp_pos _
  have hkη : 0 < k+η := by positivity
  have hnear : (k+η/2)/(k+η) < 1 := (div_lt_one hkη).mpr (by linarith)
  filter_upwards [hMain',hD.eventually (lt_mem_nhds hnear),
    tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))]
    with X hMain hnear hx
  let A := v X
  let D := quantitativeLogBudgetScale X A
  obtain ⟨H,hH,hp,hCard,hMiss⟩ := hMain
  have hA : 0 < A := log_pos hx
  have hcoef : (k+η/2)*A < (k+η)*D := by
    change (k+η/2)/(k+η) < D/A at hnear
    have hh := (div_lt_div_iff₀ hkη hA).mp hnear
    linarith only [hh]
  have hD₀ : 0 < D := pos_of_mul_pos_right ((by positivity : 0 < (k+η/2)*A).trans hcoef) hkη.le
  refine ⟨H,hH,hp,hCard.trans ?_,?_⟩
  · change (k+η/2)*log X*A/D ≤ (k+η)*log X
    apply (div_le_iff₀ hD₀).mpr
    linarith only [mul_le_mul_of_nonneg_right hcoef.le (by linarith : 0 ≤ log X)]
  · change inBlockMissFraction X (X^(3/4:ℝ)) H ≤ exp (-(log (log X))) at hMiss
    simpa only [exp_neg,exp_log (show 0 < log X by linarith),one_div] using hMiss

open Finset

private theorem quantitativeMisses_card_div_inBlock (X Y : ℝ) (S : Finset ℕ) :
    let P := primesInBlock X Y
    ((quantitativeMisses P P S).card:ℝ)/P.card =
      inBlockMissFraction X Y (S.image (fun j : ℕ => (j:ℤ))) := by
  classical
  let P := primesInBlock X Y
  let H := S.image (fun j : ℕ => (j:ℤ))
  have he : quantitativeMisses P P S = P \ coveredPrimesInBlock X Y H := by
    ext p
    constructor
    · intro hp
      obtain ⟨hP,hMiss⟩ := mem_filter.mp hp
      refine mem_sdiff.mpr ⟨hP,?_⟩
      intro hCov
      obtain ⟨_,j,hj,q,hq,he⟩ := mem_filter.mp hCov
      obtain ⟨t,ht,htj⟩ := mem_image.mp hj
      subst j
      have hh : p+t = q := by exact_mod_cast he
      exact hMiss t ht (by simpa only [hh] using hq)
    · intro hp
      obtain ⟨hP,hMiss⟩ := mem_sdiff.mp hp
      refine mem_filter.mpr ⟨hP,?_⟩
      intro t ht hq
      exact hMiss (mem_filter.mpr ⟨hP,(t:ℤ),mem_image_of_mem _ ht,p+t,hq,
        by push_cast; rfl⟩)
  change ((quantitativeMisses P P S).card:ℝ)/P.card =
    ((P \ coveredPrimesInBlock X Y H).card:ℝ)/P.card
  rw [he]

private theorem exists_quantitative_full_greedy_run (P s : Finset ℕ) (hs : s.Nonempty) :
    ∃ S : ℕ → Finset ℕ, S 0 = ∅ ∧
      ∀ i : ℕ, ∃ h ∈ s, S (i+1) = insert h (S i) ∧
        ∀ j ∈ s, ((quantitativeMisses P P (S i)).filter (fun p => p+j ∈ P)).card ≤
          ((quantitativeMisses P P (S i)).filter (fun p => p+h ∈ P)).card := by
  classical
  let gain (R : Finset ℕ) (j : ℕ) := ((quantitativeMisses P P R).filter (fun p => p+j ∈ P)).card
  let choice (R : Finset ℕ) := (exists_max_image s (gain R) hs).choose
  let S : ℕ → Finset ℕ := Nat.rec ∅ (fun _ R => insert (choice R) R)
  refine ⟨S,by simp [S],?_⟩
  intro i
  have h := (exists_max_image s (gain (S i)) hs).choose_spec
  exact ⟨choice (S i),h.1,by simp [S],h.2⟩

private theorem fixed_budget_greedy_rate_limit :
    Tendsto (fun X : ℝ =>
      let L := log X
      let A := log L
      let w := quantitativeSelectedModulus X A
      (1-2/L)*partnerBaseRate L w*(L/A)) atTop (𝓝 (exp eulerMascheroniConstant)) := by
  let v (X : ℝ) := log (log X)
  let w (X : ℝ) := quantitativeSelectedModulus X (v X)
  have hr := quantitative_log_log_intensity_admissible 1 zero_lt_one
  have hw : ∀ᶠ X : ℝ in atTop, QuantitativeLargestPrimorial (quantitativePrimorialExponent X (v X)) (w X) := by
    filter_upwards [hr,tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))] with X hr hL
    exact quantitativeSelectedModulus_spec hL hr.1
  have hA := tendsto_log_atTop.comp tendsto_log_atTop
  have hD := quantitative_budget_log_ratio_of_small_log_intensity v
    (hr.mono fun _ hx => zero_lt_one.trans_le hx.1)
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hA)
  have hInv := quantitative_inverse_rate_limit id v w 1 zero_lt_one tendsto_id hr hw
  have hInvD := hInv.div hD (by norm_num)
  rw [div_one] at hInvD
  have hInverted := hInvD.inv₀ (exp_ne_zero _)
  rw [← exp_neg,neg_neg] at hInverted
  have hb : Tendsto (fun X : ℝ => partnerBaseRate (log X) (w X)*(log X/v X))
      atTop (𝓝 (exp eulerMascheroniConstant)) := by
    refine hInverted.congr' ?_
    filter_upwards [hr,hw,quantitative_cutoff_log_error 1 1 zero_lt_one (by norm_num),
      tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))] with X hr hw hLog hL
    have hD₀ : 0 < quantitativeLogBudgetScale X (v X) :=
      (hLog (v X) hr.1 hr.2).1.trans_le (hLog (v X) hr.1 hr.2).2.1
    have hL₀ : 0 < log X := by linarith
    have hB₀ : 0 < partnerBaseRate (log X) (w X) := by
      have hW := hw.chosen.admissible.1
      have hTot := Nat.totient_pos.mpr hW
      unfold partnerBaseRate
      positivity
    change (((partnerBaseRate (log X) (w X))⁻¹*quantitativeLogBudgetScale X (v X)/log X) /
        (quantitativeLogBudgetScale X (v X)/v X))⁻¹ =
          partnerBaseRate (log X) (w X)*(log X/v X)
    field_simp [hD₀.ne',hL₀.ne',hB₀.ne',(zero_lt_one.trans_le hr.1).ne']
  have hAdj : Tendsto (fun X : ℝ => 1-2/log X) atTop (𝓝 1) := by
    have hSmall : Tendsto (fun X : ℝ => (2:ℝ)/log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_atTop
    simpa using hSmall.const_sub 1
  simpa [mul_assoc,w,v,Pi.mul_apply] using hAdj.mul hb

/-- At the fixed budget `floor (C*L/A)`, the actual maximum-gain rule
has the stated exponential upper bound, uniformly over tie choices. -/
theorem three_quarter_greedy_fixed_budget_of_selected_energy {β a B : ℝ}
    (hβ : 37/100 < β) (_hβ' : β < 3/4) (ha : 0 < a) (hB : 0 ≤ B)
    (hEnergy : QuantitativeSelectedEnergy β a B) (C : ℝ) (_hC : 0 < C) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      let P := partnerBlock X
      let A := log (log X)
      let k := ⌊C*log X/A⌋₊
      ∀ S : ℕ → Finset ℕ, S 0 = ∅ →
        (∀ i < k, ∃ h ∈ Icc 1 ⌊X^β⌋₊, S (i+1) = insert h (S i) ∧
          ∀ j ∈ Icc 1 ⌊X^β⌋₊, ((quantitativeMisses P P (S i)).filter (fun p => p+j ∈ P)).card ≤
            ((quantitativeMisses P P (S i)).filter (fun p => p+h ∈ P)).card) →
        inBlockMissFraction X (X^(3/4:ℝ)) ((S k).image (fun j : ℕ => (j:ℤ))) ≤
          exp (-(exp eulerMascheroniConstant*C)) + ε := by
  let v (X : ℝ) := log (log X)
  let w (X : ℝ) := quantitativeSelectedModulus X (v X)
  let b (X : ℝ) := (1-2/log X)*partnerBaseRate (log X) (w X)
  let D (X : ℝ) := log X / (v X)
  let scale := min 1 (a/2)
  have hscale : 0 < scale := lt_min zero_lt_one (by positivity)
  have hr := quantitative_log_log_intensity_admissible scale hscale
  have hAtTop : Tendsto D atTop atTop := reduced_window_ratio_tendsto.comp tendsto_log_atTop
  have hbD : Tendsto (fun X => b X*D X) atTop (𝓝 (exp eulerMascheroniConstant)) :=
    fixed_budget_greedy_rate_limit
  have hb₀ : Tendsto b atTop (𝓝 0) := by
    have ht := hbD.mul hAtTop.inv_tendsto_atTop
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hAtTop.eventually_gt_atTop 0] with X hX
    change b X*D X*(D X)⁻¹ = b X
    rw [mul_assoc,mul_inv_cancel₀ hX.ne',mul_one]
  let dose (X : ℝ) := C*(b X*D X)-b X
  have hDose : Tendsto dose atTop (𝓝 (C*exp eulerMascheroniConstant)) := by
    simpa [dose] using (hbD.const_mul C).sub hb₀
  let bound (X : ℝ) := exp (-dose X)+exp (-v X)/2
  have hBad := (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_log_atTop.comp tendsto_log_atTop)).div_const 2
  have hBound : Tendsto bound atTop (𝓝 (exp (-(exp eulerMascheroniConstant*C)))) := by
    have hExp := (continuous_exp.tendsto _).comp hDose.neg
    simpa [bound,mul_comm C] using hExp.add hBad
  intro ε hε
  filter_upwards [hEnergy,hr,quantitative_grid_good_sources β a B (by linarith) ha hB,
    partner_modulus_small 1 zero_lt_one,partner_modulus_small (β/2) (by linarith),
    tendsto_log_atTop.eventually_gt_atTop 2,eventually_gt_atTop (1:ℝ),
    hBound.eventually (eventually_lt_nhds (show exp (-(exp eulerMascheroniConstant*C)) <
      exp (-(exp eulerMascheroniConstant*C))+ε by linarith))]
    with X hE hr hGrid hOne hSmall hL hx hClose
  dsimp only
  intro S hS hStep
  have hL₀ : 0 < log X := by linarith
  have hw := (quantitativeSelectedModulus_spec (by linarith : 1 < log X) hr.1).chosen.admissible
  have hU : 0 ≤ partnerIntensityMax X := rpow_nonneg (div_nonneg hL₀.le (zero_le_one.trans hr.1)) _
  have hv₁ : v X ≤ partnerIntensityMax X := hr.2.trans
    (by simpa using mul_le_mul_of_nonneg_right (min_le_left 1 (a/2)) hU)
  have hv₂ := hr.2.trans (mul_le_mul_of_nonneg_right (min_le_right 1 (a/2)) hU)
  have hwX : (w X:ℝ) ≤ X := by simpa [exp_log (zero_lt_one.trans hx)] using hOne (v X) hr.1 (w X) hw
  have hws := hSmall (v X) hr.1 (w X) hw
  obtain ⟨hP,hs,hw₀,hG,hbad,hRate⟩ := hGrid (v X) hr.1 hv₂ (w X) hw.1 hwX hws (hE (v X) hr.1 hv₁)
  let P := partnerBlock X
  let s := partnerProgressionPool X β (w X)
  let G := partnerAccurate P s (log X) (partnerBaseRate (log X) (w X))
  let k := ⌊C*log X/v X⌋₊
  have hb : 0 < b X := by
    have := Nat.totient_pos.mpr hw₀
    have hb₁ : 0 < 1-2/log X := sub_pos.mpr ((div_lt_one hL₀).mpr hL)
    unfold b partnerBaseRate
    positivity
  have hb₁ : b X ≤ 1 := by
    by_cases hn : G.Nonempty
    · obtain ⟨p,hp⟩ := hn
      refine (hRate p hp).trans ?_
      have hc : (partnerHits P s p).card ≤ s.card := by
        simpa using card_le_card (subset_univ (partnerHits P s p))
      exact (div_le_one (Nat.cast_pos.mpr hs)).mpr (Nat.cast_le.mpr hc)
    · have hz := not_nonempty_iff_eq_empty.mp hn
      change ((P \ G).card:ℝ) ≤ (P.card:ℝ)*(exp (-(v X))/2) at hbad
      rw [hz,sdiff_empty] at hbad
      have ht := exp_le_one_iff.mpr (by linarith [hr.1] : -(v X) ≤ 0)
      nlinarith only [hbad,mul_le_mul_of_nonneg_left ht hP.le,hP]
  have hFloor : dose X ≤ b X*k := by
    have hfloor : C*D X < (k:ℝ)+1 := by
      simpa only [D,k,mul_div_assoc] using Nat.lt_floor_add_one (C*log X/v X)
    dsimp [dose]
    nlinarith [mul_le_mul_of_nonneg_left hfloor.le hb.le]
  have hExp : (1-b X)^k ≤ exp (-dose X) := by
    calc
      _ ≤ (exp (-b X))^k := pow_le_pow_left₀ (sub_nonneg.mpr hb₁)
        (by linarith [add_one_le_exp (-b X)]) _
      _ = exp (-(b X*k)) := by rw [← exp_nat_mul]; congr 1; ring
      _ ≤ _ := exp_le_exp.mpr (neg_le_neg hFloor)
  have hGreedy := quantitativeMisses_of_maximal_gains P s G (b X) hb.le hb₁ hs hRate S hS k (by
    intro i hi
    obtain ⟨j,hj,hSj,hBest⟩ := hStep i hi
    refine ⟨j,hSj,?_⟩
    intro t ht
    obtain ⟨ht₀,ht₁⟩ := quantitative_progression_pool_bounds X β (w X) hw₀ t ht
    exact hBest t (mem_Icc.mpr ⟨by omega,ht₁⟩))
  have hAbs : ((quantitativeMisses P P (S k)).card:ℝ) ≤ (P.card:ℝ)*bound X := by
    have h₁ := mul_le_mul_of_nonneg_right hExp hP.le
    unfold bound
    linarith [hGreedy,h₁,hbad]
  rw [← quantitativeMisses_card_div_inBlock]
  exact ((div_le_iff₀ hP).mpr
    (hAbs.trans_eq (mul_comm (P.card:ℝ) (bound X)))).trans hClose.le

/-- A full positive-radius maximum-gain run exists on each sufficiently
large prescribed block and satisfies the fixed-budget estimate. -/
theorem exists_three_quarter_greedy_fixed_budget_of_selected_energy {β a B : ℝ}
    (hβ : 37/100 < β) (hβ' : β < 3/4) (ha : 0 < a) (hB : 0 ≤ B)
    (hEnergy : QuantitativeSelectedEnergy β a B) (C : ℝ) (hC : 0 < C) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      let P := partnerBlock X
      let D := Icc 1 ⌊X^β⌋₊
      let k := ⌊C*log X/log (log X)⌋₊
      ∃ S : ℕ → Finset ℕ, S 0 = ∅ ∧
        (∀ i : ℕ, ∃ h ∈ D, S (i+1) = insert h (S i) ∧
          ∀ j ∈ D, ((quantitativeMisses P P (S i)).filter (fun p => p+j ∈ P)).card ≤
            ((quantitativeMisses P P (S i)).filter (fun p => p+h ∈ P)).card) ∧
        S k ⊆ D ∧ (S k).card ≤ k ∧
        inBlockMissFraction X (X^(3/4:ℝ)) ((S k).image (fun j : ℕ => (j:ℤ))) ≤
          exp (-(exp eulerMascheroniConstant*C)) + ε := by
  intro ε hε
  filter_upwards [three_quarter_greedy_fixed_budget_of_selected_energy hβ hβ' ha hB hEnergy C hC ε hε,
    (tendsto_rpow_atTop (by linarith : 0 < β)).eventually_ge_atTop (1:ℝ)] with X hMiss hX
  let D := Icc 1 ⌊X^β⌋₊
  have hD : D.Nonempty := by
    have h1 : ((1:ℕ):ℝ) ≤ X^β := by simpa only [Nat.cast_one] using hX
    exact ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.le_floor h1⟩⟩
  obtain ⟨S,hS,hBest⟩ := exists_quantitative_full_greedy_run (partnerBlock X) D hD
  have hRun (i : ℕ) : S i ⊆ D ∧ (S i).card ≤ i := by
    induction i with
    | zero => simp [hS]
    | succ i ih =>
      obtain ⟨h,hh,he,_⟩ := hBest i
      rw [he]
      exact ⟨insert_subset hh ih.1,(card_insert_le _ _).trans (Nat.succ_le_succ ih.2)⟩
  exact ⟨S,hS,hBest,(hRun _).1,(hRun _).2,hMiss S hS (fun i _ => hBest i)⟩

end PrimeShifts
