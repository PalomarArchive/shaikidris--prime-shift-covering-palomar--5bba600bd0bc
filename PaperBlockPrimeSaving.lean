module
public import PaperBlockMixedGeometry
public import ProgressionVariableInterval
public import DistributionNormalizationLimit
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- All-powers von Mangoldt savings transfer to prime-only progression
savings on either exact real paper block. -/
theorem paper_block_prime_bigO_of_mangoldt (α κ θ τ : ℝ)
    (hα : 0 < α) (hακ : α < κ) (hτ : 0 < τ) (hτθ : τ < θ)
    (hθ : θ ≤ 1) (hmargin : κ+1/2 < τ) (half : Bool)
    (hMangoldt : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff α L),
        maxMangoldtBlockError (paperBlockStart half θ L) (paperBlockLength half θ L) q) /
          paperBlockLength half θ L) * L^T) atTop (𝓝 0)) :
    ∀ T : ℕ, ∃ A : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff α L),
        maxReducedProgressionError (primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L))
          (paperBlockLength half θ L) q) ≤ A * (paperBlockLength half θ L / L^T) := by
  have hK : ∀ᶠ L : ℝ in atTop, (paperCorrelationCutoff α L:ℝ) ≤ Real.exp (κ*L) := by
    filter_upwards [real_full_correlation_geometry α κ θ τ hα hακ hτ hτθ hθ hmargin] with L h
    exact h.1
  have hgeometry : ∀ᶠ L : ℝ in atTop,
      (paperCorrelationCutoff α L:ℝ) ≤ Real.exp (κ*L) ∧
      1 ≤ paperBlockStart half θ L + paperBlockLength half θ L ∧
      paperBlockStart half θ L + paperBlockLength half θ L ≤ 2*Real.exp L ∧
      Real.exp (τ*L) ≤ paperBlockLength half θ L := by
    cases half with
    | false =>
      filter_upwards [hK,eventually_ge_atTop (1:ℝ)] with L hk hL
      have hx : (1:ℝ) ≤ Real.exp L := by
        simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ L by linarith)
      have hy : Real.exp (θ*L) ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith)
      have hl : Real.exp (τ*L) ≤ Real.exp (θ*L) := Real.exp_le_exp.mpr (by nlinarith)
      simp only [paperBlockStart,paperBlockLength,Bool.false_eq_true,ite_false]
      exact ⟨hk,by have := Real.exp_pos (θ*L); linarith,by linarith,hl⟩
    | true =>
      filter_upwards [right_half_block_geometry κ θ τ hθ hτθ (paperCorrelationCutoff α) hK] with L hh
      simpa only [paperBlockStart,paperBlockLength,ite_true] using hh
  intro T
  refine ⟨1,?_⟩
  have hlim := prime_progression_saving_variable_interval κ τ hmargin T
    (paperCorrelationCutoff α) (paperBlockStart half θ) (paperBlockLength half θ) hgeometry (hMangoldt T)
  have he := hlim.eventually (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [he,hgeometry,eventually_ge_atTop (1:ℝ)] with L he hg hL
  have hy : 0 < paperBlockLength half θ L := (Real.exp_pos _).trans_le hg.2.2.2
  have hl : 0 < L := by linarith
  have hv : 0 < L^T := pow_pos hl _
  simp only [one_mul]
  apply (le_div_iff₀ hv).2
  have he' : ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff α L),
      maxReducedProgressionError (primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L))
        (paperBlockLength half θ L) q) * L^T) / paperBlockLength half θ L ≤ 1 := by
    convert he.le using 1 <;> ring
  have hfinal := (div_le_iff₀ hy).mp he'
  simpa only [one_mul] using hfinal

#print axioms paper_block_prime_bigO_of_mangoldt
end PrimeShifts
