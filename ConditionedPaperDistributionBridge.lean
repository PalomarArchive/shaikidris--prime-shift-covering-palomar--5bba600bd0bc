module
public import ConditionedPaperUniformSelected
public import DistributionNormalizationLimit
public import MomentFourthRounded
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Increasing a modulus cutoff can only increase the nonnegative error sum. -/
theorem paper_mangoldt_modulus_sum_mono (X Y : ℝ) {K K' : ℕ} (hK : K ≤ K') :
    (∑ q ∈ squarefreeCorrelationModuli K, maxMangoldtBlockError X Y q) ≤
      ∑ q ∈ squarefreeCorrelationModuli K', maxMangoldtBlockError X Y q := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨hq,hs⟩ := Finset.mem_filter.mp hq
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo,hhi.trans hK⟩,hs⟩
  · intro q hq hnot
    exact max_mangoldt_block_error_nonneg X Y q

/-- The two cutoffs in the existing distribution hypothesis dominate the
smaller common cutoff needed by the new paper-block moment theorem. -/
theorem paper_distribution_cutoffs_fit (η α β : ℝ) (hαβ : α ≤ β)
    (hα : α ≤ (η+η)+(η+η)) :
    ∀ᶠ L : ℝ in atTop,
      paperCorrelationCutoff α L ≤ paperCorrelationCutoff β L ∧
      paperCorrelationCutoff α L ≤ (⌈Real.exp (η*L)⌉₊)^4 := by
  filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
  constructor
  · exact Nat.ceil_le_ceil (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hαβ hL))
  · apply Nat.ceil_le.mpr
    calc
      Real.exp (α*L) ≤ Real.exp (((η+η)+(η+η))*L) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα hL)
      _ ≤ ((⌈Real.exp (η*L)⌉₊)^4:ℕ) :=
        fourth_cutoff_of_single η L _ (Nat.le_ceil _)

/-- The paper's all-powers full and right-half distribution hypotheses imply
both normalized savings at the smaller common moment cutoff. -/
theorem paper_moment_savings_of_distribution_bigO
    (M : ℕ) (η α β θ : ℝ) (hαβ : α ≤ β)
    (hα : α ≤ (η+η)+(η+η))
    (hFullO : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff β L),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) ≤
        C * (Real.exp (θ*L) / L^T))
    (hHalfO : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (η*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) ≤
        C * ((Real.exp (θ*L)/2) / L^T)) :
    Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff α L),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
          Real.exp (θ*L)) * L^(2*((M+M)+5)+3+⌈((2:ℝ)^(M+M))^2⌉₊)) atTop (𝓝 0) ∧
    Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff α L),
        maxMangoldtBlockError (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^(2*((M+M)+5)+3+⌈((2:ℝ)^(M+M))^2⌉₊)) atTop (𝓝 0) := by
  have hfit := paper_distribution_cutoffs_fit η α β hαβ hα
  have hF : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff α L),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) ≤
        C * (Real.exp (θ*L) / L^T) := by
    intro T
    obtain ⟨C,hC⟩ := hFullO T
    refine ⟨C,?_⟩
    filter_upwards [hfit,hC] with L hf hc
    exact (paper_mangoldt_modulus_sum_mono _ _ hf.1).trans hc
  have hH : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff α L),
        maxMangoldtBlockError (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) ≤
        C * ((Real.exp (θ*L)/2) / L^T) := by
    intro T
    obtain ⟨C,hC⟩ := hHalfO T
    refine ⟨C,?_⟩
    filter_upwards [hfit,hC] with L hf hc
    exact (paper_mangoldt_modulus_sum_mono _ _ hf.2).trans hc
  constructor
  · exact tendsto_normalized_of_arbitrary_power_savings _ _
      (Filter.Eventually.of_forall (fun L => Finset.sum_nonneg (fun q hq => max_mangoldt_block_error_nonneg _ _ _)))
      (Filter.Eventually.of_forall (fun L => Real.exp_pos _)) hF _
  · exact tendsto_normalized_of_arbitrary_power_savings _ _
      (Filter.Eventually.of_forall (fun L => Finset.sum_nonneg (fun q hq => max_mangoldt_block_error_nonneg _ _ _)))
      (Filter.Eventually.of_forall (fun L => by positivity)) hH _

#print axioms paper_moment_savings_of_distribution_bigO
end PrimeShifts
