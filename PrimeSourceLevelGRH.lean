module
public import PrimeUniformResidueGRH
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # Power savings for the actual short-window progression sum -/

namespace PrimeShifts

open Filter Finset Real Asymptotics
open scoped Topology

/-- A power cut strictly below θ − 1/2 leaves room for every fixed
logarithmic saving. The maximum includes all reduced residue classes
and every real sublength up to the prescribed length. -/
theorem prescribed_source_level_of_primitive
    (h : CompletePrimitiveMangoldtEstimate) {θ σ : ℝ}
    (hθ : θ ≤ 1) (hgap : σ < θ-1/2) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop,
      (∑ q ∈ Finset.Icc 1 ⌊T^σ⌋₊,
        sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
          K * (T^θ / (Real.log T)^k) := by
  obtain ⟨B,hB,he⟩ := source_maximum_error_of_primitive h
  have hl := (isLittleO_log_rpow_rpow_atTop ((k+2:ℕ):ℝ)
    (by linarith : 0 < θ-σ-1/2)).bound (by norm_num : (0:ℝ) < 1)
  refine ⟨B,hB.le,?_⟩
  filter_upwards [he,hl,eventually_ge_atTop (4:ℝ)] with T hh hlog hT
  have ht : 0 < T := by linarith
  have ht1 : 1 < T := by linarith
  have hL := log_pos ht1
  have htθ : T^θ ≤ T := (rpow_le_rpow_of_exponent_le ht1.le hθ).trans_eq (rpow_one _)
  have hs : T^σ ≤ T/2 := by
    refine (rpow_le_rpow_of_exponent_le ht1.le (by linarith : σ ≤ 1/2)).trans ?_
    rw [← sqrt_eq_rpow]
    exact (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  have hqcut : (⌊T^σ⌋₊:ℝ) ≤ T^σ := Nat.floor_le (by positivity)
  have hl' : log T ^ (k+2) ≤ T^(θ-σ-1/2) := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hL.le (k+2)),abs_of_nonneg (Real.rpow_nonneg ht.le _),
      one_mul] using hlog
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 ⌊T^σ⌋₊, B * √T * log T ^ 2 := by
      refine sum_le_sum fun q hq => hh _ htθ q (mem_Icc.mp hq).1 ?_
      exact (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (hqcut.trans hs)
    _ ≤ T^σ * (B * √T * log T ^ 2) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right hqcut (by positivity)
    _ = B * (T^σ * √T * log T^(k+2) / log T^k) := by rw [pow_add]; field_simp
    _ ≤ B * (T^σ * √T * T^(θ-σ-1/2) / log T^k) := by gcongr
    _ = _ := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add ht,← Real.rpow_add ht,
        show σ+1/2+(θ-σ-1/2) = θ by ring]

/-- The source level used by the manuscript density criterion.
The scale T is the integer floor of twice the starting point. -/
theorem prescribed_source_level_grh (h : DirichletGRH)
    {θ : ℝ} (hθlow : 7/12 < θ) (hθ : θ ≤ 1) :
    ∀ k : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ L : ℝ in atTop,
        let T : ℝ := ⌊2 * Real.exp L⌋₊
        (∑ q ∈ Finset.Icc 1 ⌊T^((θ-11/20)/2)⌋₊,
          sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
          K * (T^θ / (Real.log T)^k) := by
  intro k
  obtain ⟨K,hK,hb⟩ := prescribed_source_level_of_primitive
    (completeWeighted_of_grh_ordinary h (ordinaryChebyshevSqrtEstimate_grh h))
    hθ (by linarith : (θ-11/20)/2 < θ-1/2) k
  have ht : Tendsto (fun L : ℝ => (⌊2 * Real.exp L⌋₊:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
      (Real.tendsto_exp_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)))
  exact ⟨K,hK,ht.eventually hb⟩

end PrimeShifts
