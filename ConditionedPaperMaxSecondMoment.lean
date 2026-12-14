module
public import ConditionedPaperSource
public import ProgressionHalfRoundingLimit
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Both paper-block second moments follow from one maximum-order saving
per block; source-prime nonzero targets are derived from shift geometry. -/
theorem conditioned_paper_second_moment_from_max_savings
    (M : ℕ) (w χ : ℝ → ℝ)
    (η r : ℝ) (hη : 0 < η) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, η ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (σ ρ σ' κ θ τ : ℝ) (hσ : 0 < σ) (hσρ : σ < ρ) (hρσ' : ρ < σ')
    (hσ'κ : σ' < κ) (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (hmargin : κ+1/2 < τ) (hησ : η+η ≤ σ)
    (hFull : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ' L),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
          Real.exp (θ*L)) * L^(2*((M+M)+5)+3+⌈((2:ℝ)^(M+M))^2⌉₊)) atTop (𝓝 0))
    (hHalf : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ' L),
        maxMangoldtBlockError (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^(2*((M+M)+5)+3+⌈((2:ℝ)^(M+M))^2⌉₊)) atTop (𝓝 0))
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (b : ℝ → ℕ) (C0 : ℝ) (hC0 : 0 ≤ C0)
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧
      (∀ x ∈ J L, x ≠ 0) ∧ (∀ x ∈ J L, |x| ≤ D L) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      ((J L).card:ℝ)*(((primorial (smallRadiusCutoff L):ℝ)/
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C0 ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a)) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ (primesInBlock (Real.exp L) (Real.exp (θ*L))).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) /
          (Real.exp (θ*L) / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ (J L) L) atTop (𝓝 0) ∧
    Tendsto (fun L : ℝ =>
      (∑ n ∈ (primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2)).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) /
          ((Real.exp (θ*L)/2) / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ (J L) L) atTop (𝓝 0) := by
  have hF := conditioned_mangoldt_saving_all_orders M
    (fun L => ∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ' L),
      maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q)
    (fun L => Real.exp (θ*L))
    (Filter.Eventually.of_forall (fun L => Finset.sum_nonneg (fun q hq => max_mangoldt_block_error_nonneg _ _ _)))
    (Filter.Eventually.of_forall (fun L => Real.exp_pos _)) hFull
  have hH := conditioned_mangoldt_saving_all_orders M
    (fun L => ∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ' L),
      maxMangoldtBlockError (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q)
    (fun L => Real.exp (θ*L)/2)
    (Filter.Eventually.of_forall (fun L => Finset.sum_nonneg (fun q hq => max_mangoldt_block_error_nonneg _ _ _)))
    (Filter.Eventually.of_forall (fun L => by positivity)) hHalf
  have hD : ∀ᶠ L : ℝ in atTop, (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ J L, |a| ≤ D L := by
    filter_upwards [hdata] with L hd
    exact ⟨hd.2.2.1,hd.2.2.2.2.1⟩
  have hnonzero := paper_blocks_shift_targets_nonzero θ J D hD
  apply conditioned_paper_second_moment_from_mangoldt M w χ η r hη hr hw hwcompact hχ hcut hvanish
    σ ρ σ' κ θ τ hσ hσρ hρσ' hσ'κ hτ hτθ hθ hmargin hησ hF hH J D b C0 hC0
  filter_upwards [hdata,hnonzero] with L hd hn
  refine ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,hd.2.2.2.2.1,hd.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.1,hd.2.2.2.2.2.2.2.1,hd.2.2.2.2.2.2.2.2,?_,?_⟩
  · intro n hn' a ha
    exact hn.1 n (Finset.mem_filter.mp hn').1 a ha
  · intro n hn' a ha
    exact hn.2 n (Finset.mem_filter.mp hn').1 a ha

#print axioms conditioned_paper_second_moment_from_max_savings
end PrimeShifts
