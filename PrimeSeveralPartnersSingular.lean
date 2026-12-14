module
public import PrimeSharpShiftSingularMasked
public import PrimeShifts.SignedHolderCoverage
public import Mathlib.Topology.Algebra.InfiniteSum.Field

@[expose] public section

/-! # Sharp singular-sum bounds for selected signed shifts -/

namespace PrimeShifts

open Filter Finset Real Asymptotics
open scoped Topology

private noncomputable def oneShiftTwinFactor (p : ℕ) : ℝ :=
  if p = 2 then 2 else 1 - 1/((p : ℝ)-1)^2

private theorem oneShiftTwinFactor_pos {p : ℕ} (hp : p.Prime) : 0 < oneShiftTwinFactor p := by
  unfold oneShiftTwinFactor
  split_ifs with h
  · norm_num
  · have hp' : (2 : ℝ) < p := by exact_mod_cast (lt_of_le_of_ne hp.two_le (Ne.symm h))
    have : 1 < ((p : ℝ)-1)^2 := by nlinarith [sq_nonneg ((p : ℝ)-2)]
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr this)

private theorem oneShiftTwinFactor_mul_base {p : ℕ} (hp : p.Prime) :
    oneShiftTwinFactor p * primeFactorBase p = (1 - 1/(p : ℝ))⁻¹ := by
  by_cases hp₂ : p = 2
  · subst p
    norm_num [oneShiftTwinFactor,primeFactorBase]
  have hpN : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp₂)
  have hp' : (2 : ℝ) < p := by exact_mod_cast hpN
  rw [oneShiftTwinFactor,ite_eq_right hp₂,primeFactorBase,ite_eq_left hpN]
  have hp₀ : (p : ℝ) ≠ 0 := by linarith
  have h₁ : (p : ℝ)-1 ≠ 0 := by linarith
  have h₂ : (p : ℝ)-2 ≠ 0 := by linarith
  field_simp
  ring

private theorem constantShift_residue_count (a : ℤ) (p : ℕ) :
    (occupiedNonzeroResidues (fun _ : Fin 2 => a) p).card = if (p : ℤ) ∣ a then 0 else 1 := by
  have hs : shiftValues (fun _ : Fin 2 => a % (p : ℤ)) = {a % (p : ℤ)} := by
    ext z
    simp [shiftValues,eq_comm]
  unfold occupiedNonzeroResidues
  rw [hs]
  by_cases h : (p : ℤ) ∣ a
  · simp [h,Int.emod_eq_zero_of_dvd h]
  · have hn : a % (p : ℤ) ≠ 0 := fun hzero => h (Int.dvd_of_emod_eq_zero hzero)
    rw [erase_eq_of_notMem (by simpa only [mem_singleton] using Ne.symm hn),card_singleton,ite_eq_right h]

private theorem oneShift_factor_norm_le_twin (a : ℤ) (ha : a ≠ 0) {p : ℕ} (hp : p.Prime) :
    ‖singularPrimeFactor 2 (fun _ => a) p‖ ≤ oneShiftTwinFactor p *
      (if p ∈ a.natAbs.primeFactors then primeFactorBase p else 1) := by
  let r := (occupiedNonzeroResidues (fun _ : Fin 2 => a) p).card
  have hr := constantShift_residue_count a p
  change r = _ at hr
  have hr₁ : r ≤ 1 := by rw [hr]; split_ifs <;> omega
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hp₁ : (p : ℝ)-1 ≠ 0 := by linarith
  have hg : 0 < 1-1/(p : ℝ) := sub_pos.mpr ((div_lt_one hp₀).mpr (by linarith))
  have hrR : (r : ℝ) ≤ 1 := by exact_mod_cast hr₁
  have hn : 0 ≤ 1 - ((r : ℝ)+1)/(p : ℝ) :=
    sub_nonneg.mpr ((div_le_one hp₀).mpr (by linarith))
  have hcast : singularPrimeFactor 2 (fun _ => a) p =
      (((1-((r : ℝ)+1)/(p : ℝ))/(1-1/(p : ℝ))^2 : ℝ) : ℂ) := by
    rw [singularPrimeFactor,ite_eq_left hp,constantShiftValues_card]
    push_cast
    rfl
  rw [hcast,Complex.norm_real,Real.norm_of_nonneg (div_nonneg hn (sq_nonneg _))]
  have hdvd : (p : ℤ) ∣ a ↔ p ∈ a.natAbs.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨fun h => ⟨hp, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr ha⟩,
      fun h => Int.natCast_dvd.mpr h.2.1⟩
  by_cases h : (p : ℤ) ∣ a
  · rw [ite_eq_left (hdvd.mp h),oneShiftTwinFactor_mul_base hp,hr,ite_eq_left h]
    norm_num only [Nat.cast_zero,zero_add]
    apply le_of_eq
    field_simp
  rw [ite_eq_right (mt hdvd.mpr h),mul_one,hr,ite_eq_right h]
  by_cases hp' : p = 2
  · subst p
    norm_num [oneShiftTwinFactor]
  rw [oneShiftTwinFactor,ite_eq_right hp']
  push_cast
  apply le_of_eq
  field_simp
  ring

private noncomputable def finiteTwinProduct (v : ℕ) : ℝ :=
  ∏ p ∈ primeCutoff v, oneShiftTwinFactor p

private theorem finiteTwinProduct_pos (v : ℕ) : 0 < finiteTwinProduct v := by
  exact prod_pos fun p hp => oneShiftTwinFactor_pos (mem_filter.mp hp).2

private theorem singularFactor_eq_prod_primeFactorBase (n : ℕ) :
    singularFactor n = ∏ p ∈ n.primeFactors, primeFactorBase p := by
  unfold singularFactor primeFactorBase
  rw [prod_filter]

private theorem finiteTwinProduct_mul_singular_primorial (v : ℕ) :
    finiteTwinProduct v * singularFactor (primorial v) =
      (primorial v : ℝ)/(primorial v).totient := by
  have hcut : (primorial v).primeFactors = primeCutoff v := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp',hdvd,_⟩ := Nat.mem_primeFactors.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hp'.dvd_primorial_iff.mp hdvd)),hp'⟩
    · intro hp
      obtain ⟨hI,hp'⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr
        ⟨hp',hp'.dvd_primorial_iff.mpr (Nat.le_of_lt_succ (mem_range.mp hI)),primorial_ne_zero _⟩
  rw [finiteTwinProduct,singularFactor_eq_prod_primeFactorBase,hcut,← prod_mul_distrib]
  have hprod : (∏ p ∈ primeCutoff v, oneShiftTwinFactor p * primeFactorBase p) =
      ∏ p ∈ primeCutoff v, (1-1/(p : ℝ))⁻¹ :=
    prod_congr rfl fun p hp => oneShiftTwinFactor_mul_base (mem_filter.mp hp).2
  rw [hprod]
  have hm := primorialDensityRatio_eq_totient v
  unfold primorialDensityRatio at hm
  have hc : (∏ p ∈ primeCutoff v, (((1-1/(p : ℝ))⁻¹ : ℝ) : ℂ)) =
      (((primorial v : ℝ)/(primorial v).totient : ℝ) : ℂ) := by
    push_cast
    exact hm
  exact_mod_cast hc

/-- The finite twin factors suffice for an upper bound. Beyond the cutoff,
the removed factors are at most one after extracting `F(|a|)`. -/
private theorem oneShift_singular_norm_le_finiteTwin (v : ℕ) (hv : 2 ≤ v) (a : ℤ) (ha : a ≠ 0) :
    ‖∏' p : ℕ, singularPrimeFactor 2 (fun _ => a) p‖ ≤
      finiteTwinProduct v * singularFactor a.natAbs := by
  classical
  let S := primeCutoff v
  let T := a.natAbs.primeFactors
  let f (p : ℕ) := if p ∈ S then oneShiftTwinFactor p else 1
  let g (p : ℕ) := if p ∈ T then primeFactorBase p else 1
  have hsub (p : ℕ) : ‖singularPrimeFactor 2 (fun _ => a) p‖ ≤ f p*g p := by
    by_cases hp : p.Prime
    · have hf : oneShiftTwinFactor p ≤ f p := by
        by_cases hs : p ∈ S
        · simp [f,hs]
        have hp₂ : p ≠ 2 := by
          intro he
          subst p
          exact hs (by simp [S,primeCutoff,hv,hp])
        simp only [f,ite_eq_right hs,oneShiftTwinFactor,ite_eq_right hp₂]
        exact sub_le_self _ (by positivity)
      have h := oneShift_factor_norm_le_twin a ha hp
      have hg : 0 ≤ g p := by
        unfold g
        split_ifs
        · exact (zero_le_one.trans (primeFactorBase_ge_one _))
        · norm_num
      exact h.trans (mul_le_mul_of_nonneg_right hf hg)
    have hs : p ∉ S := fun hs => hp (mem_filter.mp hs).2
    have ht : p ∉ T := fun ht => hp (Nat.prime_of_mem_primeFactors ht)
    simp [singularPrimeFactor,hp,f,g,hs,ht]
  have hf : Multipliable f := by
    apply multipliable_of_hasFiniteMulSupport
    refine (finite_toSet S).subset fun p hp => ?_
    change p ∈ S
    by_contra h
    exact hp (by simp [f,h])
  have hg : Multipliable g := by
    apply multipliable_of_hasFiniteMulSupport
    refine (finite_toSet T).subset fun p hp => ?_
    change p ∈ T
    by_contra h
    exact hp (by simp [g,h])
  have hSeries := singularPrimeFactor_multipliable 2 (fun _ => a) (fun _ => ha)
  rw [hSeries.norm_tprod]
  have hle : (∏' p : ℕ, ‖singularPrimeFactor 2 (fun _ => a) p‖) ≤ ∏' p : ℕ, f p*g p :=
    le_of_tendsto_of_tendsto' hSeries.norm.hasProd (hf.mul hg).hasProd fun S =>
      prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => hsub p)
  refine hle.trans_eq ?_
  rw [hf.tprod_mul hg]
  congr 1
  · rw [tprod_eq_prod (s := S) (fun p hp => ite_eq_right hp)]
    exact prod_congr rfl (fun p hp => ite_eq_left hp)
  · rw [singularFactor_eq_prod_primeFactorBase,tprod_eq_prod (s := T) (fun p hp => ite_eq_right hp)]
    exact prod_congr rfl (fun p hp => ite_eq_left hp)

/-- A real cardinality cap can be used directly in Hölder. The finite twin
factor then combines with the moment estimate's primorial at `m+1`. -/
theorem selected_singular_norm_sum_le (H : Finset ℤ) (D B : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (hD : 0 ≤ D) (hB : 0 < B) (hH : AdmissibleShifts D H) (hCard : (H.card : ℝ) ≤ B) :
    ∑ a ∈ H, ‖∏' p : ℕ, singularPrimeFactor 2 (fun _ => a) p‖ ≤
      B * ((2*D/B)*exp 8)^((m : ℝ)⁻¹) * ((primorial (m+1) : ℝ)/(primorial (m+1)).totient) := by
  let R := ⌊D⌋₊
  let F := singularFactor (primorial (m+1))
  let T := finiteTwinProduct (m+1)
  let q := (m : ℝ)⁻¹
  have hm₀ : 0 < m := by omega
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ m by omega))
  have hF : 0 < F := singularFactor_pos _
  have hT : 0 < T := finiteTwinProduct_pos _
  have hR : (R : ℝ) ≤ D := Nat.floor_le hD
  have hA := admissible_natAbs_bound D hD H hH
  have hmoment : ∑ a ∈ H, singularFactor a.natAbs ^ m ≤ 2*D*(F^m*exp 8) := by
    calc
      _ ≤ 2*∑ n ∈ Icc 1 R, singularFactor n^m := signed_moment_bound H R m hA
      _ ≤ 2*((R : ℝ)*(F^m*exp 8)) :=
        mul_le_mul_of_nonneg_left (singular_moment_bounded_by_small_primes R m hm) (by norm_num)
      _ = 2*(R : ℝ)*(F^m*exp 8) := by ring
      _ ≤ _ := by gcongr
  have hnonneg : 0 ≤ ∑ a ∈ H, singularFactor a.natAbs ^ m :=
    sum_nonneg fun a _ => pow_nonneg (singularFactor_pos a.natAbs).le _
  have hholder : ∑ a ∈ H, singularFactor a.natAbs ≤ B^(1-q)*(2*D*(F^m*exp 8))^q := by
    refine (finite_holder H m (by omega)).trans ?_
    refine mul_le_mul (rpow_le_rpow (Nat.cast_nonneg _) hCard (sub_nonneg.mpr hq₁))
      (rpow_le_rpow hnonneg hmoment hq₀) (rpow_nonneg hnonneg _) (rpow_nonneg hB.le _)
  have hrewrite : B^(1-q)*(2*D*(F^m*exp 8))^q = B*((2*D/B)*exp 8)^q*F := by
    rw [show 2*D*(F^m*exp 8) = (2*D*exp 8)*F^m by ring,
      mul_rpow (by positivity) (pow_nonneg hF.le _),
      pow_rpow_inv_natCast hF.le hm₀.ne', rpow_sub hB, rpow_one,
      show 2*D/B*exp 8 = (2*D*exp 8)/B by ring,
      div_rpow (by positivity) hB.le]
    ring
  rw [hrewrite] at hholder
  calc
    _ ≤ ∑ a ∈ H, T * singularFactor a.natAbs :=
      sum_le_sum fun a ha => oneShift_singular_norm_le_finiteTwin _ (by omega) a (hH a ha).1
    _ = T * ∑ a ∈ H, singularFactor a.natAbs := (mul_sum ..).symm
    _ ≤ T * (B*((2*D/B)*exp 8)^q*F) := mul_le_mul_of_nonneg_left hholder hT.le
    _ = B*((2*D/B)*exp 8)^q*(T*F) := by ring
    _ = _ := by rw [finiteTwinProduct_mul_singular_primorial]

private theorem primorial_ratio_div_log_tendsto :
    Tendsto (fun x : ℝ => ((primorial ⌊x⌋₊ : ℝ)/(primorial ⌊x⌋₊).totient)/log x)
      atTop (𝓝 (exp eulerMascheroniConstant)) := by
  have hlog : log ~[atTop] log := IsEquivalent.refl
  have h := primorial_over_totient_asymptotic.div hlog
  refine (h.congr_right ?_).tendsto_const
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  change exp eulerMascheroniConstant * log x / log x = _
  rw [mul_div_cancel_right₀ _ (log_pos hx).ne']
  rfl

/-- The sharp selected-list norm for arbitrary radii and arbitrary real
cardinality caps with divergent ratio `2D/B`. -/
theorem eventually_selected_singular_norm_sum_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ U : ℝ in atTop, ∀ (D B : ℝ) (H : Finset ℤ),
      0 ≤ D → 0 < B → 2*D/B = U → AdmissibleShifts D H → (H.card : ℝ) ≤ B →
      ∑ a ∈ H, ‖∏' p : ℕ, singularPrimeFactor 2 (fun _ => a) p‖ ≤
        (exp eulerMascheroniConstant+ε)*B*log (log U) := by
  let g := exp eulerMascheroniConstant
  have hg : 0 < g := exp_pos _
  obtain ⟨M,hM₁,hM⟩ : ∃ M : ℝ, 1 ≤ M ∧ exp (2/M)*(g+ε/3) < g+2*ε/3 := by
    have hdiv : Tendsto (fun M : ℝ => 2/M) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hlim := hdiv.rexp.mul_const (g+ε/3)
    rw [exp_zero,one_mul] at hlim
    have hev := (eventually_ge_atTop (1 : ℝ)).and
      (hlim.eventually (eventually_lt_nhds (show g+ε/3 < g+2*ε/3 by linarith)))
    obtain ⟨M,hM₁,hM⟩ := hev.exists
    exact ⟨M,hM₁,hM⟩
  have hM₀ : 0 < M := by linarith
  let m (U : ℝ) : ℕ := ⌈M*log U⌉₊
  have hm : Tendsto m atTop atTop := tendsto_nat_ceil_atTop.comp (tendsto_log_atTop.const_mul_atTop hM₀)
  have hmp : Tendsto (fun U : ℝ => ((m U+1 : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_add,Nat.cast_one,Function.comp_def] using
      tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop.comp hm)
  have hratio := primorial_ratio_div_log_tendsto.comp hmp
  let C := log (M+2)
  have hlimit : Tendsto (fun U : ℝ => exp (2/M)*(g+ε/3)*(1+C/log (log U))) atTop
      (𝓝 (exp (2/M)*(g+ε/3))) := by
    have h : Tendsto (fun U : ℝ => C/log (log U)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_log_atTop)
    simpa only [add_zero,mul_one] using ((h.const_add 1).const_mul (exp (2/M)*(g+ε/3)))
  filter_upwards [hratio.eventually (eventually_lt_nhds (show g < g+ε/3 by linarith)),
    hm.eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop 8,eventually_ge_atTop (2 : ℝ),
    hlimit.eventually (eventually_lt_nhds (hM.trans (by linarith : g+2*ε/3 < g+ε)))]
    with U hratioU hmU hlogU hU₂ hlimU D B H hD hB hU hH hcard
  have hU₀ : 0 < U := by linarith
  have hG : 0 < log (log U) := log_pos (by linarith)
  have hmR : 0 < (m U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hceil : M*log U ≤ (m U : ℝ) := Nat.le_ceil _
  have hround : (m U : ℝ) < M*log U+1 := Nat.ceil_lt_add_one (by positivity)
  have hpower : (U*exp 8)^((m U : ℝ)⁻¹) ≤ exp (2/M) := by
    rw [rpow_def_of_pos (by positivity : 0 < U*exp 8),log_mul hU₀.ne' (exp_ne_zero _),log_exp]
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hceil (by positivity : 0 ≤ 2/M)
    have heq : M*log U*(2/M) = 2*log U := by field_simp
    rw [heq] at h
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hmR).mpr (by linarith only [hlogU,h])
  have hlogBound : log ((m U+1 : ℕ) : ℝ) ≤ log (log U)+C := by
    have hle : ((m U+1 : ℕ) : ℝ) ≤ (M+2)*log U := by push_cast; linarith only [hround,hlogU]
    have h := log_le_log (by positivity) hle
    rw [log_mul (by linarith : M+2 ≠ 0) (by linarith : log U ≠ 0)] at h
    exact h.trans_eq (add_comm _ _)
  let W := primorial (m U+1)
  have ht : 0 < log ((m U+1 : ℕ) : ℝ) := log_pos (by exact_mod_cast (show 1 < m U+1 by omega))
  have hnorm : (W : ℝ)/W.totient ≤ (g+ε/3)*(log (log U)+C) := by
    change ((primorial ⌊((m U+1 : ℕ) : ℝ)⌋₊ : ℝ)/(primorial ⌊((m U+1 : ℕ) : ℝ)⌋₊).totient)/
      log ((m U+1 : ℕ) : ℝ) < g+ε/3 at hratioU
    rw [Nat.floor_natCast] at hratioU
    exact ((div_lt_iff₀ ht).mp hratioU).le.trans
      (mul_le_mul_of_nonneg_left hlogBound (by positivity))
  have h := selected_singular_norm_sum_le H D B (m U) hmU hD hB hH hcard
  rw [hU] at h
  have hmul := mul_le_mul hpower hnorm (by positivity : 0 ≤ (W : ℝ)/W.totient) (exp_pos _).le
  refine h.trans ((by nlinarith only [mul_le_mul_of_nonneg_left hmul hB.le] :
    B*(U*exp 8)^((m U : ℝ)⁻¹)*((W : ℝ)/W.totient) ≤
      B*(exp (2/M)*(g+ε/3)*(log (log U)+C))).trans ?_)
  have heq : B*(exp (2/M)*(g+ε/3)*(log (log U)+C)) =
      B*log (log U)*(exp (2/M)*(g+ε/3)*(1+C/log (log U))) := by field_simp
  rw [heq]
  have hlast := mul_le_mul_of_nonneg_left hlimU.le (by positivity : 0 ≤ B*log (log U))
  nlinarith only [hlast]

end PrimeShifts
