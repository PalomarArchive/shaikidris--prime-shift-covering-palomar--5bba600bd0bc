module
public import MomentPhysicalOperators
public import CorrelationGivenWeight
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section

/-! # The one-shift sieve cutoff and its diagonal coefficient -/

namespace PrimeShifts

open Finset MeasureTheory Set
open scoped ContDiff SchwartzMap

noncomputable def cutoffTensor {m : ℕ} (f : Fin m → ℝ → ℝ) (v : Fin m → ℝ) : ℂ :=
  ∏ i, (f i (v i) : ℂ)

/-- The test applied to the logarithmic coordinates of the actual divisor tuple. -/
noncomputable def squaredDivisorTest (m : ℕ) (χ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℂ :=
  cutoffTensor (fun _ => χ) x.ofLp

theorem squaredDivisorTest_contDiff {m : ℕ} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (squaredDivisorTest m χ) := by
  unfold squaredDivisorTest cutoffTensor
  apply contDiff_prod
  intro i _
  exact Complex.ofRealCLM.contDiff.comp (hχ.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)

theorem squaredDivisorTest_compactSupport {m : ℕ} {χ : ℝ → ℝ}
    (hχ : ∀ x, 1 < |x| → χ x = 0) : HasCompactSupport (squaredDivisorTest m χ) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm
  let K : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1) 1)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  apply HasCompactSupport.of_support_subset_isCompact (hK.image e.continuous)
  intro x hx
  refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
  intro i _
  by_contra hi
  have hi' : 1 < |(e.symm x) i| := by
    apply lt_of_not_ge
    exact fun h => hi (abs_le.mp h)
  have hz : squaredDivisorTest m χ x = 0 := by
    unfold squaredDivisorTest cutoffTensor
    apply prod_eq_zero (mem_univ i)
    exact_mod_cast hχ _ hi'
  exact hx hz

theorem cutoffTensor_line_hasDerivAt {m : ℕ} (f : Fin m → ℝ → ℝ)
    (i : Fin m) (hf : Differentiable ℝ (f i)) (v : Fin m → ℝ) :
    HasDerivAt (fun t : ℝ => cutoffTensor f (fun q => v q + if q = i then t else 0))
      (((deriv (f i) (v i) : ℝ) : ℂ) * ∏ j ∈ univ.erase i, (f j (v j) : ℂ)) 0 := by
  let A : ℂ := ∏ j ∈ univ.erase i, (f j (v j) : ℂ)
  have he (t : ℝ) : cutoffTensor f (fun q => v q + if q = i then t else 0) =
      (f i (v i+t) : ℂ) * A := by
    unfold cutoffTensor A
    rw [← mul_prod_erase univ _ (mem_univ i)]
    simp only [eq_self, ite_true]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    simp [(mem_erase.mp hj).1]
  have hd : HasDerivAt (fun t : ℝ => f i (v i+t)) (deriv (f i) (v i)) 0 := by
    have h₀ : HasDerivAt (f i) (deriv (f i) (v i)) (v i + (0:ℝ)) := by
      simpa using (hf (v i)).hasDerivAt
    exact HasDerivAt.comp_const_add (v i) 0 h₀
  rw [funext he]
  exact hd.ofReal_comp.mul_const A

theorem negativeCoordinateDerivative_cutoffTensor {m : ℕ} (f : Fin m → ℝ → ℝ)
    (i : Fin m) (hf : Differentiable ℝ (f i)) :
    negativeCoordinateDerivative (cutoffTensor f) i =
      cutoffTensor (Function.update f i (fun t => -deriv (f i) t)) := by
  funext v
  unfold negativeCoordinateDerivative
  rw [(cutoffTensor_line_hasDerivAt f i hf v).deriv]
  unfold cutoffTensor
  rw [← mul_prod_erase univ _ (mem_univ i)]
  simp only [Function.update_self, Complex.ofReal_neg, neg_mul]
  congr 2
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (mem_erase.mp hj).1]

noncomputable def squaredCutoffEnergy (χ : ℝ → ℝ) : ℝ :=
  ∫ t : ℝ in Set.Ioi 0, (deriv χ t)^2

private theorem diagonalPairList_fin_one : diagonalPairList 1 = [(0, 1)] := by
  have h : (univ : Finset (Fin 1)) = {0} := by ext i; fin_cases i; simp
  rw [diagonalPairList, h, toList_singleton]
  rfl

/-- The two copies of one cutoff give the energy in Green and Tao's Lemma D.2. -/
theorem squaredDivisorTest_pair_kernel (a : ℤ) (χ : ℝ → ℝ) (hχ : Differentiable ℝ χ)
    (W : 𝓢((Fin 2 → ℝ), ℂ)) (hW : CorrelationDampedRep (squaredDivisorTest 2 χ) W) :
    (∫ y, W y * repeatedCoordinateKernel
      (fun _ : Fin 2 => a) y) =
      (squaredCutoffEnergy χ : ℂ) := by
  let f : Fin 2 → ℝ → ℝ := fun _ => χ
  let g := Function.update f (0 : Fin 2) (fun t => -deriv χ t)
  have hg : Differentiable ℝ (g (1 : Fin 2)) := by simp [g, f, hχ]
  have htest : (fun v : Fin 2 → ℝ => squaredDivisorTest 2 χ (WithLp.toLp 2 v)) = cutoffTensor f := rfl
  have hd : physicalPairDifferentiable (cutoffTensor f) (diagonalPairList 1) := by
    rw [diagonalPairList_fin_one]
    change (∀ v : Fin 2 → ℝ, DifferentiableAt ℝ
      (fun t : ℝ => cutoffTensor f (fun q => v q + if q = 0 then t else 0)) 0) ∧
      (∀ v : Fin 2 → ℝ, DifferentiableAt ℝ
        (fun t : ℝ => negativeCoordinateDerivative (cutoffTensor f) 0
          (fun q => v q + if q = 1 then t else 0)) 0) ∧ True
    refine ⟨fun v => (cutoffTensor_line_hasDerivAt f 0 hχ v).differentiableAt, ?_, trivial⟩
    intro v
    rw [negativeCoordinateDerivative_cutoffTensor f 0 hχ]
    exact (cutoffTensor_line_hasDerivAt g 1 hg v).differentiableAt
  have hd' : physicalPairDifferentiable (fun v : Fin 2 → ℝ => squaredDivisorTest 2 χ (WithLp.toLp 2 v))
      (diagonalPairList 1) := by simpa only [htest] using hd
  have h := diagonal_kernel_eq_physical (j := 1) (squaredDivisorTest 2 χ) W hW
    (fun _ : Fin 1 => a) (fun _ _ _ => Subsingleton.elim _ _) hd'
  have hConst : Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => a) =
      (fun _ : Fin 2 => a) := by
    funext i
    fin_cases i <;> rfl
  rw [hConst] at h
  rw [htest, diagonalPairList_fin_one] at h
  rw [h]
  simp only [physicalPairOperators, physicalPairOperator]
  rw [negativeCoordinateDerivative_cutoffTensor f 0 hχ,
    negativeCoordinateDerivative_cutoffTensor g 1 hg]
  rw [squaredCutoffEnergy, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  simp [cutoffTensor, Fin.prod_univ_two, f, g, pow_two]

private noncomputable def cutoffSlope (δ t : ℝ) : ℝ :=
  Real.smoothTransition (t/δ) * Real.smoothTransition ((1-t)/δ)

private theorem cutoffSlope_nonneg (δ t : ℝ) : 0 ≤ cutoffSlope δ t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem cutoffSlope_le_one (δ t : ℝ) : cutoffSlope δ t ≤ 1 := by
  unfold cutoffSlope
  simpa using mul_le_mul (Real.smoothTransition.le_one (t/δ))
    (Real.smoothTransition.le_one ((1-t)/δ)) (Real.smoothTransition.nonneg _) (by norm_num : (0:ℝ) ≤ 1)

private theorem cutoffSlope_contDiff (δ : ℝ) : ContDiff ℝ ∞ (cutoffSlope δ) := by
  unfold cutoffSlope
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ))

private theorem cutoffSlope_zero_left {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ 0) : cutoffSlope δ t = 0 := by
  simp [cutoffSlope, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hδ.le)]

private theorem cutoffSlope_zero_right {δ t : ℝ} (hδ : 0 < δ) (ht : 1 ≤ t) : cutoffSlope δ t = 0 := by
  simp [cutoffSlope, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le)]

private theorem cutoffSlope_one {δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc δ (1-δ)) :
    cutoffSlope δ t = 1 := by
  have h₁ : 1 ≤ t/δ := (le_div_iff₀ hδ).mpr (by simpa using ht.1)
  have h₂ : 1 ≤ (1-t)/δ := (le_div_iff₀ hδ).mpr (by linarith [ht.2])
  simp [cutoffSlope, Real.smoothTransition.one_of_one_le h₁, Real.smoothTransition.one_of_one_le h₂]

private theorem integral_cutoffSlope_power_bounds {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (n : ℕ) :
    1-2*δ ≤ (∫ t in (0:ℝ)..1, cutoffSlope δ t ^ n) ∧
      (∫ t in (0:ℝ)..1, cutoffSlope δ t ^ n) ≤ 1 := by
  have hcont := (cutoffSlope_contDiff δ).continuous.pow n
  have hmid : (∫ t in δ..1-δ, cutoffSlope δ t ^ n) = 1-2*δ := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ))]
    · simp; ring
    · intro t ht
      rw [uIcc_of_le (by linarith : δ ≤ 1-δ)] at ht
      simp [cutoffSlope_one hδ ht]
  constructor
  · rw [← hmid]
    exact intervalIntegral.integral_mono_interval hδ.le (by linarith) (by linarith)
      (ae_of_all _ fun t => pow_nonneg (cutoffSlope_nonneg δ t) _) (hcont.intervalIntegrable _ _)
  · have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
      (hcont.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
      (fun t _ => pow_le_one₀ (cutoffSlope_nonneg δ t) (cutoffSlope_le_one δ t))
    simpa using h

private noncomputable def cutoffSlopeMass (δ : ℝ) : ℝ := ∫ t in (0:ℝ)..1, cutoffSlope δ t

private noncomputable def oneSidedSquaredCutoff (δ t : ℝ) : ℝ :=
  1 - (∫ x in (0:ℝ)..t, cutoffSlope δ x) / cutoffSlopeMass δ

private theorem oneSidedSquaredCutoff_hasDerivAt (δ t : ℝ) :
    HasDerivAt (oneSidedSquaredCutoff δ) (-(cutoffSlope δ t / cutoffSlopeMass δ)) t := by
  have hc := (cutoffSlope_contDiff δ).continuous
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact (hd.div_const _).const_sub 1

private theorem oneSidedSquaredCutoff_contDiff (δ : ℝ) : ContDiff ℝ ∞ (oneSidedSquaredCutoff δ) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t => (oneSidedSquaredCutoff_hasDerivAt δ t).differentiableAt, ?_⟩
  have he : deriv (oneSidedSquaredCutoff δ) = fun t => -(cutoffSlope δ t / cutoffSlopeMass δ) :=
    funext fun t => (oneSidedSquaredCutoff_hasDerivAt δ t).deriv
  rw [he]
  exact ((cutoffSlope_contDiff δ).div_const _).neg

private theorem oneSidedSquaredCutoff_left {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ 0) :
    oneSidedSquaredCutoff δ t = 1 := by
  have he : (∫ x in (0:ℝ)..t, cutoffSlope δ x) = 0 := by
    exact (intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => by
      rw [uIcc_of_ge ht] at hx
      exact cutoffSlope_zero_left hδ hx.2).trans (by simp)
  simp [oneSidedSquaredCutoff, he]

private theorem oneSidedSquaredCutoff_right {δ t : ℝ} (hδ : 0 < δ) (hM : 0 < cutoffSlopeMass δ)
    (ht : 1 ≤ t) : oneSidedSquaredCutoff δ t = 0 := by
  have he : (∫ x in (1:ℝ)..t, cutoffSlope δ x) = 0 := by
    exact (intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => by
      rw [uIcc_of_le ht] at hx
      exact cutoffSlope_zero_right hδ hx.1).trans (by simp)
  have hc := (cutoffSlope_contDiff δ).continuous
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 t)
  rw [he,add_zero] at h
  unfold oneSidedSquaredCutoff
  rw [← h]
  change 1 - cutoffSlopeMass δ / cutoffSlopeMass δ = 0
  simp [hM.ne']

private theorem oneSidedSquaredCutoff_bounds {δ : ℝ} (hδ : 0 < δ) (hM : 0 < cutoffSlopeMass δ)
    (t : ℝ) : 0 ≤ oneSidedSquaredCutoff δ t ∧ oneSidedSquaredCutoff δ t ≤ 1 := by
  by_cases ht₀ : t ≤ 0
  · rw [oneSidedSquaredCutoff_left hδ ht₀]
    norm_num
  by_cases ht₁ : 1 ≤ t
  · rw [oneSidedSquaredCutoff_right hδ hM ht₁]
    norm_num
  have hb₀ : 0 ≤ (∫ x in (0:ℝ)..t, cutoffSlope δ x) :=
    intervalIntegral.integral_nonneg_of_forall (le_of_not_ge ht₀) (cutoffSlope_nonneg δ)
  have hb₁ : (∫ x in (0:ℝ)..t, cutoffSlope δ x) ≤ cutoffSlopeMass δ :=
    intervalIntegral.integral_mono_interval le_rfl (le_of_not_ge ht₀) (le_of_not_ge ht₁)
      (ae_of_all _ (cutoffSlope_nonneg δ)) ((cutoffSlope_contDiff δ).continuous.intervalIntegrable _ _)
  exact ⟨sub_nonneg.mpr ((div_le_one hM).mpr hb₁), sub_le_self _ (div_nonneg hb₀ hM.le)⟩

private noncomputable def normalizedSquaredCutoff (δ t : ℝ) : ℝ :=
  oneSidedSquaredCutoff δ t * oneSidedSquaredCutoff δ (-t)

private theorem normalizedSquaredCutoff_deriv_right {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    deriv (normalizedSquaredCutoff δ) t = -(cutoffSlope δ t / cutoffSlopeMass δ) := by
  have hneg : HasDerivAt (fun x => oneSidedSquaredCutoff δ (-x)) 0 t := by
    have h := (oneSidedSquaredCutoff_hasDerivAt δ (-t)).comp t (hasDerivAt_neg t)
    simpa [Function.comp_def,cutoffSlope_zero_left hδ (neg_nonpos.mpr ht)] using h
  have h := ((oneSidedSquaredCutoff_hasDerivAt δ t).mul hneg).deriv
  change deriv (fun x => oneSidedSquaredCutoff δ x * oneSidedSquaredCutoff δ (-x)) t = _
  simpa [Pi.mul_def, oneSidedSquaredCutoff_left hδ (neg_nonpos.mpr ht)] using h

private theorem normalizedSquaredCutoff_energy {δ : ℝ} (hδ : 0 < δ) :
    squaredCutoffEnergy (normalizedSquaredCutoff δ) =
      (∫ t in (0:ℝ)..1, cutoffSlope δ t ^ 2) / (cutoffSlopeMass δ)^2 := by
  unfold squaredCutoffEnergy
  calc
    _ = ∫ t in Ioi (0:ℝ), cutoffSlope δ t^2 / (cutoffSlopeMass δ)^2 := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change deriv (normalizedSquaredCutoff δ) t^2 = cutoffSlope δ t^2 / (cutoffSlopeMass δ)^2
      rw [normalizedSquaredCutoff_deriv_right hδ (le_of_lt ht), neg_sq, div_pow]
    _ = ∫ t in Ioc (0:ℝ) 1, cutoffSlope δ t^2 / (cutoffSlopeMass δ)^2 := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ ht => ht.1)
      intro t ht
      have ht' : 1 ≤ t := le_of_not_gt fun h => ht.2 ⟨ht.1,h.le⟩
      simp [cutoffSlope_zero_right hδ ht']
    _ = _ := by rw [integral_div, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]

/-- For each positive tolerance the test is smooth, supported on `[-1,1]`,
has value one at zero, and has positive D.2 energy below `1 + ε`. -/
theorem exists_squaredDivisorCutoff (ε : ℝ) (hε : 0 < ε) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ χ 0 = 1 ∧ (∀ t, 1 < |t| → χ t = 0) ∧
      (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧ 0 < squaredCutoffEnergy χ ∧ squaredCutoffEnergy χ < 1+ε := by
  let δ := ε/(4*(1+ε))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ < 1/2 := by
    unfold δ
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hM := integral_cutoffSlope_power_bounds hδ hδ' 1
  simp only [pow_one] at hM
  change 1-2*δ ≤ cutoffSlopeMass δ ∧ cutoffSlopeMass δ ≤ 1 at hM
  have hM₀ : 0 < cutoffSlopeMass δ := (by linarith : 0 < 1-2*δ).trans_le hM.1
  let χ := normalizedSquaredCutoff δ
  refine ⟨χ, (oneSidedSquaredCutoff_contDiff δ).mul
    ((oneSidedSquaredCutoff_contDiff δ).comp contDiff_neg), ?_, ?_, ?_, ?_⟩
  · simp [χ, normalizedSquaredCutoff, oneSidedSquaredCutoff_left hδ (show (0:ℝ) ≤ 0 from le_rfl)]
  · intro t ht
    by_cases ht₀ : 0 ≤ t
    · rw [abs_of_nonneg ht₀] at ht
      simp [χ, normalizedSquaredCutoff, oneSidedSquaredCutoff_right hδ hM₀ ht.le]
    · rw [abs_of_neg (lt_of_not_ge ht₀)] at ht
      simp [χ, normalizedSquaredCutoff, oneSidedSquaredCutoff_right hδ hM₀ ht.le]
  · intro t
    have h₁ := oneSidedSquaredCutoff_bounds hδ hM₀ t
    have h₂ := oneSidedSquaredCutoff_bounds hδ hM₀ (-t)
    refine ⟨mul_nonneg h₁.1 h₂.1, ?_⟩
    simpa [χ, normalizedSquaredCutoff] using mul_le_mul h₁.2 h₂.2 h₂.1 (by norm_num : (0:ℝ) ≤ 1)
  · have hTwo := (integral_cutoffSlope_power_bounds hδ hδ' 2).1
    rw [normalizedSquaredCutoff_energy hδ]
    refine ⟨div_pos ((by linarith : 0 < 1-2*δ).trans_le hTwo) (sq_pos_of_pos hM₀), ?_⟩
    have hc := (cutoffSlope_contDiff δ).continuous
    have hnum : (∫ t in (0:ℝ)..1, cutoffSlope δ t^2) ≤ cutoffSlopeMass δ :=
      intervalIntegral.integral_mono_on (by norm_num) ((hc.pow 2).intervalIntegrable _ _)
        (hc.intervalIntegrable _ _) (fun t _ => by
          rw [pow_two]
          exact mul_le_of_le_one_right (cutoffSlope_nonneg δ t) (cutoffSlope_le_one δ t))
    have hcross : 1 < (1+ε) * (1-2*δ) := by
      dsimp [δ]
      field_simp [show 1+ε ≠ 0 by linarith]
      nlinarith
    have hsmall : 1 / (cutoffSlopeMass δ) < 1+ε :=
      (div_lt_iff₀ hM₀).mpr (hcross.trans_le
        (mul_le_mul_of_nonneg_left hM.1 (by positivity)))
    exact ((div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans_eq
      (by field_simp [hM₀.ne'])).trans_lt hsmall


private theorem squaredCutoffEnergy_eq_integral (χ : ℝ → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hχ : ∀ t, ρ < t → χ t = 0) :
    squaredCutoffEnergy χ = ∫ t in (0:ℝ)..ρ, (deriv χ t)^2 := by
  rw [squaredCutoffEnergy,intervalIntegral.integral_of_le hρ.le]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ ht => ht.1)
  intro t ht
  have ht' : ρ < t := lt_of_not_ge fun h => ht.2 ⟨ht.1,h⟩
  have he : χ =ᶠ[nhds t] (fun _ : ℝ => (0:ℝ)) := by
    filter_upwards [Ioi_mem_nhds ht'] with u hu
    exact hχ u hu
  rw [((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq he).deriv]
  norm_num

private theorem squaredCutoffEnergy_rescale (χ : ℝ → ℝ) (hχ : Differentiable ℝ χ)
    (hCut : ∀ t, 1 < t → χ t = 0) (ρ : ℝ) (hρ : 0 < ρ) :
    squaredCutoffEnergy (fun t => χ (t/ρ)) = squaredCutoffEnergy χ / ρ := by
  have hcutρ : ∀ t, ρ < t → χ (t/ρ)=0 := fun t ht => hCut (t/ρ)
    ((one_lt_div hρ).mpr ht)
  rw [squaredCutoffEnergy_eq_integral _ hρ hcutρ,
    squaredCutoffEnergy_eq_integral _ zero_lt_one hCut]
  have hderiv (t : ℝ) : deriv (fun s => χ (s/ρ)) t = deriv χ (t/ρ)/ρ := by
    simpa [Function.comp_def,div_eq_mul_inv] using
      ((hχ (t/ρ)).hasDerivAt.comp t ((hasDerivAt_id t).div_const ρ)).deriv
  simp_rw [hderiv,div_pow, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_comp_div (fun t => (deriv χ t)^2) hρ.ne']
  simp only [zero_div,div_self hρ.ne',smul_eq_mul]
  field_simp [hρ.ne']

/-- The real prime-hit test has actual support radius `ρ`, is one at
the origin, and its one-shift Fourier coefficient can approach `1 / ρ`. -/
theorem exists_scaled_squaredDivisorCutoff (ρ ε : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hε : 0 < ε) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ χ 0 = 1 ∧ (∀ t, ρ < |t| → χ t = 0) ∧
      (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧
      0 < squaredCutoffEnergy χ ∧ squaredCutoffEnergy χ < (1+ε)/ρ ∧
      ∃ W : 𝓢((Fin 2 → ℝ), ℂ), CorrelationDampedRep (squaredDivisorTest 2 χ) W ∧
        ∀ a : ℤ, (∫ y, W y * repeatedCoordinateKernel (fun _ : Fin 2 => a) y) =
          (squaredCutoffEnergy χ : ℂ) := by
  obtain ⟨χ,hχ,hAtZero,hCut,hUnit,hEnergy,hSmall⟩ := exists_squaredDivisorCutoff ε hε
  let χρ (t : ℝ) := χ (t/ρ)
  have hχρ : ContDiff ℝ ∞ χρ := hχ.comp (contDiff_id.div_const ρ)
  have hCutρ (t : ℝ) (ht : ρ < |t|) : χρ t = 0 := by
    apply hCut
    rw [abs_div,abs_of_pos hρ]
    exact (one_lt_div hρ).mpr ht
  have hEnergyρ := squaredCutoffEnergy_rescale χ (hχ.differentiable (by simp))
    (fun t ht => hCut t (ht.trans_le (le_abs_self _))) ρ hρ
  obtain ⟨W,hW⟩ := compact_test_damped_fourier (squaredDivisorTest 2 χρ)
    (squaredDivisorTest_compactSupport fun t ht => hCutρ t (hρ₁.trans_lt ht))
    (squaredDivisorTest_contDiff hχρ)
  refine ⟨χρ,hχρ,by simpa [χρ],hCutρ,fun t => hUnit (t/ρ),?_,?_,W,hW,?_⟩
  · rw [hEnergyρ]
    exact div_pos hEnergy hρ
  · rw [hEnergyρ]
    exact div_lt_div_of_pos_right hSmall hρ
  · intro a
    exact squaredDivisorTest_pair_kernel a χρ (hχρ.differentiable (by simp)) W hW

end PrimeShifts
