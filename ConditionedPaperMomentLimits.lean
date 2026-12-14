module
public import ConditionedPaperMomentAssembly
public import ConditionedPaperOffDiagonal
public import ConditionedDiagonalMomentSquare
public import MomentConditionedConvergence
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The sum of diagonal errors is the actual diagonal block minus the
paper's binomial-coefficient main term. -/
theorem conditioned_paper_diag_error_eq (M j : ℕ) (w χ : ℝ → ℝ)
    (J : Finset ℤ) (N : ℕ) (P : Finset ℕ) (Y L : ℝ) (b : ℕ) :
    (∑ S ∈ J.powersetCard j,
      (conditionedFixedCorrelation M j j w χ L N P Y b S S -
       (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^j *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ))) =
    conditionedPaperDiagBlock M j w χ J N P Y L b - conditionedClassMain M j w χ J L := by
  classical
  simp only [Finset.sum_sub_distrib, conditionedPaperDiagBlock,
    conditionedClassMain, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
  ring

/-- The actual unequal-pair block uses a family satisfying the dimension and
subset hypotheses of the paper-scale off-diagonal estimate. -/
theorem conditioned_paper_off_family_valid (J : Finset ℤ) (j k : ℕ) :
    let Q := ((J.powerset.filter (fun S => S.card = j)).product
      (J.powerset.filter (fun T => T.card = k))).filter (fun p => p.1 ≠ p.2)
    Q ⊆ J.powerset.product J.powerset ∧
      (∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ p.1 ≠ p.2) := by
  classical
  constructor
  · intro p hp
    have ⟨hp',_⟩ := Finset.mem_filter.mp hp
    have ⟨hs,ht⟩ := Finset.mem_product.mp hp'
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hs).1,(Finset.mem_filter.mp ht).1⟩
  · intro p hp
    have ⟨hp',hne⟩ := Finset.mem_filter.mp hp
    have ⟨hs,ht⟩ := Finset.mem_product.mp hp'
    exact ⟨(Finset.mem_filter.mp hs).2,(Finset.mem_filter.mp ht).2,hne⟩

theorem conditioned_paper_diagonal_block_limits (M j : ℕ) (w χ : ℝ → ℝ)
    (η r : ℝ) (hη : 0 < η) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, η ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (σ ρ σ' κ θ τ : ℝ) (hσ : 0 < σ) (hσρ : σ < ρ) (hρσ' : ρ < σ')
    (hσ'κ : σ' < κ) (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (hmargin : κ+1/2 < τ)
    (hησ : η+η ≤ σ)
    (hFull : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ' L),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
          Real.exp (θ*L)) * L^(2*((j+j)+5)+3+⌈((2:ℝ)^(j+j))^2⌉₊)) atTop (𝓝 0))
    (hHalf : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ' L),
        maxMangoldtBlockError (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^(2*((j+j)+5)+3+⌈((2:ℝ)^(j+j))^2⌉₊)) atTop (𝓝 0))
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (b : ℝ → ℕ) (C0 : ℝ) (hC0 : 0 ≤ C0)
    (hdata : ∀ᶠ L : ℝ in atTop,
      1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧
      (∀ x ∈ J L, x ≠ 0) ∧ (∀ x ∈ J L, |x| ≤ D L) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      ((J L).card:ℝ)*(((primorial (smallRadiusCutoff L):ℝ)/
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C0) :
    Tendsto (fun L : ℝ => conditionedPaperDiagBlock M j w χ (J L) (paperCorrelationCutoff σ L)
      (primesInBlock (Real.exp L) (Real.exp (θ*L))) (Real.exp (θ*L)) L (b L) -
      conditionedClassMain M j w χ (J L) L) atTop (𝓝 0) ∧
    Tendsto (fun L : ℝ => conditionedPaperDiagBlock M j w χ (J L) (paperCorrelationCutoff σ L)
      (primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2))
      (Real.exp (θ*L)/2) L (b L) - conditionedClassMain M j w χ (J L) L) atTop (𝓝 0) := by
  have hest := conditioned_diagonal_moment_square M j w χ η r hη hr hw hwcompact hχ hcut hvanish
    σ ρ σ' κ θ τ hσ hσρ hρσ' hσ'κ hτ hτθ hθ hmargin hησ hFull hHalf
  have hb : ∀ ε > 0, ∀ᶠ L : ℝ in atTop,
      |conditionedPaperDiagBlock M j w χ (J L) (paperCorrelationCutoff σ L)
        (primesInBlock (Real.exp L) (Real.exp (θ*L))) (Real.exp (θ*L)) L (b L) -
        conditionedClassMain M j w χ (J L) L| ≤ ε*C0^j ∧
      |conditionedPaperDiagBlock M j w χ (J L) (paperCorrelationCutoff σ L)
        (primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2))
        (Real.exp (θ*L)/2) L (b L) - conditionedClassMain M j w χ (J L) L| ≤ ε*C0^j := by
    intro ε hε
    filter_upwards [hdata,hest ε hε] with L hd he
    rcases hd with ⟨hD,hDL,hnz,hbound,hb,hbc,hmass⟩
    have hh := he (D L) (b L) (J L) C0 hD hDL hnz hbound hb hbc hC0 hmass
    rw [conditioned_paper_diag_error_eq, conditioned_paper_diag_error_eq] at hh
    simpa only [mul_comm] using hh
  constructor
  · apply tendsto_zero_of_vanishing_plus_small _ (fun _ => 0) (C0^j) (pow_nonneg hC0 _)
    · exact tendsto_const_nhds
    · intro ε hε
      filter_upwards [hb ε hε] with L hh
      simpa using hh.1
  · apply tendsto_zero_of_vanishing_plus_small _ (fun _ => 0) (C0^j) (pow_nonneg hC0 _)
    · exact tendsto_const_nhds
    · intro ε hε
      filter_upwards [hb ε hε] with L hh
      simpa using hh.2

theorem conditioned_paper_off_block_limits (M j k : ℕ) (w χ : ℝ → ℝ)
    (η r : ℝ) (hη : 0 < η) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, η ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (σ ρ σ' κ θ τ : ℝ) (hσ : 0 < σ) (hσρ : σ < ρ) (hρσ' : ρ < σ')
    (hσ'κ : σ' < κ) (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (hmargin : κ+1/2 < τ)
    (hησ : η+η ≤ σ)
    (hFull : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ' L),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
          Real.exp (θ*L)) * L^(2*((j+k)+5)+3+⌈((2:ℝ)^(j+k))^2⌉₊)) atTop (𝓝 0))
    (hHalf : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ' L),
        maxMangoldtBlockError (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^(2*((j+k)+5)+3+⌈((2:ℝ)^(j+k))^2⌉₊)) atTop (𝓝 0))
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (b : ℝ → ℕ) (C0 : ℝ) (hC0 : 0 ≤ C0)
    (hdata : ∀ᶠ L : ℝ in atTop,
      1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧
      (∀ x ∈ J L, x ≠ 0) ∧ (∀ x ∈ J L, |x| ≤ D L) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      ((J L).card:ℝ)*(((primorial (smallRadiusCutoff L):ℝ)/
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C0) :
    Tendsto (fun L : ℝ => conditionedPaperOffBlock M j k w χ (J L) (paperCorrelationCutoff σ L)
      (primesInBlock (Real.exp L) (Real.exp (θ*L))) (Real.exp (θ*L)) L (b L)) atTop (𝓝 0) ∧
    Tendsto (fun L : ℝ => conditionedPaperOffBlock M j k w χ (J L) (paperCorrelationCutoff σ L)
      (primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2))
      (Real.exp (θ*L)/2) L (b L)) atTop (𝓝 0) := by
  have hest := conditioned_offdiagonal_paper_sum M j k w χ η r hη hr hw hwcompact hχ hcut hvanish
    σ ρ σ' κ θ τ hσ hσρ hρσ' hσ'κ hτ hτθ hθ hmargin hησ hFull hHalf
  let C : ℝ := ∑ t ∈ Finset.range (j+k+1), (4*C0)^t
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb : ∀ ε > 0, ∀ᶠ L : ℝ in atTop,
      |conditionedPaperOffBlock M j k w χ (J L) (paperCorrelationCutoff σ L)
        (primesInBlock (Real.exp L) (Real.exp (θ*L))) (Real.exp (θ*L)) L (b L)| ≤ ε*C ∧
      |conditionedPaperOffBlock M j k w χ (J L) (paperCorrelationCutoff σ L)
        (primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2))
        (Real.exp (θ*L)/2) L (b L)| ≤ ε*C := by
    intro ε hε
    filter_upwards [hdata,hest ε hε] with L hd he
    rcases hd with ⟨hD,hDL,hnz,hbound,hb,hbc,hmass⟩
    let Q := (((J L).powerset.filter (fun S => S.card = j)).product
      ((J L).powerset.filter (fun T => T.card = k))).filter (fun p => p.1 ≠ p.2)
    have hvalid := conditioned_paper_off_family_valid (J L) j k
    have hh := he (J L) Q (D L) (b L) C0 hvalid.1 hvalid.2 hD hDL hnz hbound hb hbc hC0 hmass
    simpa only [conditionedPaperOffBlock, Q, C] using hh
  constructor
  · apply tendsto_zero_of_vanishing_plus_small _ (fun _ => 0) C hC
    · exact tendsto_const_nhds
    · intro ε hε
      filter_upwards [hb ε hε] with L hh
      simpa using hh.1
  · apply tendsto_zero_of_vanishing_plus_small _ (fun _ => 0) C hC
    · exact tendsto_const_nhds
    · intro ε hε
      filter_upwards [hb ε hε] with L hh
      simpa using hh.2

#print axioms conditioned_paper_off_block_limits
#print axioms conditioned_paper_diagonal_block_limits
#print axioms conditioned_paper_diag_error_eq
#print axioms conditioned_paper_off_family_valid
end PrimeShifts
