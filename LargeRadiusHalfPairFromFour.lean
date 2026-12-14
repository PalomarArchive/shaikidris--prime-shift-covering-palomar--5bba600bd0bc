module
public import LargeRadiusHalfPrepared
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- The four-block real-half saving also controls the pair cutoff; no
separate distribution assumption is needed for the second moment. -/
theorem right_half_pair_saving_of_four (ρ θ : ℝ)
    (hReal4 : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0)) :
    ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (ρ*L)⌉₊ * ⌈Real.exp (ρ*L)⌉₊),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0) := by
  intro T
  apply squeeze_zero' ?_ ?_ (hReal4 T)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    apply mul_nonneg
    · apply div_nonneg ?_ (by positivity)
      exact Finset.sum_nonneg (fun q hq => max_mangoldt_block_error_nonneg _ _ _)
    · exact pow_nonneg hL _
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    let N : ℕ := ⌈Real.exp (ρ*L)⌉₊
    have hN : 1 ≤ N := Nat.one_le_ceil_iff.mpr (Real.exp_pos _)
    have hN24 : N*N ≤ N^4 := by
      have hh := pow_le_pow_right₀ hN (show (2:ℕ) ≤ 4 by omega)
      simpa only [pow_two] using hh
    have hsub : squarefreeCorrelationModuli (N*N) ⊆ squarefreeCorrelationModuli (N^4) := by
      intro q hq
      obtain ⟨hmem,hqsf⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1,hqle⟩ := Finset.mem_Icc.mp hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1,hqle.trans hN24⟩,hqsf⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q => maxMangoldtBlockError
      (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) hsub
      (fun q hq hn => max_mangoldt_block_error_nonneg _ _ _)
    have hdiv := div_le_div_of_nonneg_right hsum (show (0:ℝ) ≤ Real.exp (θ*L)/2 by positivity)
    exact mul_le_mul_of_nonneg_right hdiv (pow_nonneg hL T)

theorem right_half_missed_fraction_one_saving
    (ρ σ θ τ B : ℝ) (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ)
    (hθ : θ ≤ 1) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ+1/2 < τ) (hB : 0 ≤ B)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hD : ∀ᶠ L : ℝ in atTop, L^2 ≤ (D L:ℝ))
    (hbudget : ∀ᶠ L : ℝ in atTop, ((J L).card:ℝ) ≤ B*L / Real.log (Real.log ((D L:ℝ)/L)))
    (hshifts : ∀ᶠ L : ℝ in atTop,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D L ∧ (∀ a ∈ J L, |a| ≤ D L) ∧ (D L:ℝ) ≤ Real.exp L)
    (hReal4 : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop,
      δ ≤ (((primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)) \
        coveredPrimes (rightHalfStart θ L) (rightHalfLength θ L) (J L)).card:ℝ) /
          (primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)).card := by
  exact right_half_missed_fraction_prepared ρ σ θ τ B hρ hgap hθ hτ hτθ hmargin hB J D hD hbudget hshifts
    (right_half_pair_saving_of_four ρ θ hReal4) hReal4

#print axioms right_half_missed_fraction_one_saving
#print axioms right_half_pair_saving_of_four
end PrimeShifts
