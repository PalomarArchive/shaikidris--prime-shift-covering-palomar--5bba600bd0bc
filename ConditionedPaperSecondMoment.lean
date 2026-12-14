module
public import ConditionedPaperMomentLimits
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The actual conditioned second moments on both exact paper blocks have the
finite diagonal main term, assuming the displayed progression savings. -/
theorem conditioned_paper_second_moment_from_mangoldt
    (M : ℕ) (w χ : ℝ → ℝ)
    (η r : ℝ) (hη : 0 < η) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, η ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (σ ρ σ' κ θ τ : ℝ) (hσ : 0 < σ) (hσρ : σ < ρ) (hρσ' : ρ < σ')
    (hσ'κ : σ' < κ) (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (hmargin : κ+1/2 < τ) (hησ : η+η ≤ σ)
    (hFull : ∀ s ≤ M+M, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ' L),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
          Real.exp (θ*L)) * L^(2*(s+5)+3+⌈((2:ℝ)^s)^2⌉₊)) atTop (𝓝 0))
    (hHalf : ∀ s ≤ M+M, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ' L),
        maxMangoldtBlockError (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^(2*(s+5)+3+⌈((2:ℝ)^s)^2⌉₊)) atTop (𝓝 0))
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (b : ℝ → ℕ) (C0 : ℝ) (hC0 : 0 ≤ C0)
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧
      (∀ x ∈ J L, x ≠ 0) ∧ (∀ x ∈ J L, |x| ≤ D L) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      ((J L).card:ℝ)*(((primorial (smallRadiusCutoff L):ℝ)/
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C0 ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a) ∧
      (∀ n ∈ (primesInBlock (Real.exp L) (Real.exp (θ*L))).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b L), ∀ a ∈ J L, (n:ℤ)+a ≠ 0) ∧
      (∀ n ∈ (primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2)).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b L), ∀ a ∈ J L, (n:ℤ)+a ≠ 0)) :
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
  have hd : ∀ᶠ L : ℝ in atTop,
      1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ (∀ x ∈ J L, x ≠ 0) ∧
      (∀ x ∈ J L, |x| ≤ D L) ∧ b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      ((J L).card:ℝ)*(((primorial (smallRadiusCutoff L):ℝ)/
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C0 := by
    filter_upwards [hdata] with L h
    exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1⟩
  have hbase : ∀ᶠ L : ℝ in atTop,
      Real.exp ((η+η)*L) ≤ paperCorrelationCutoff σ L := by
    filter_upwards [hdata] with L h
    calc
      _ ≤ Real.exp (σ*L) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hησ h.1.le)
      _ ≤ paperCorrelationCutoff σ L := Nat.le_ceil _
  have hdiag (j : ℕ) (hj : j ≤ M) :=
    conditioned_paper_diagonal_block_limits M j w χ η r hη hr hw hwcompact hχ hcut hvanish
      σ ρ σ' κ θ τ hσ hσρ hρσ' hσ'κ hτ hτθ hθ hmargin hησ
      (hFull (j+j) (Nat.add_le_add hj hj)) (hHalf (j+j) (Nat.add_le_add hj hj)) J D b C0 hC0 hd
  have hoff (j k : ℕ) (hj : j ≤ M) (hk : k ≤ M) :=
    conditioned_paper_off_block_limits M j k w χ η r hη hr hw hwcompact hχ hcut hvanish
      σ ρ σ' κ θ τ hσ hσρ hρσ' hσ'κ hτ hτθ hθ hmargin hησ
      (hFull (j+k) (Nat.add_le_add hj hk)) (hHalf (j+k) (Nat.add_le_add hj hk)) J D b C0 hC0 hd
  constructor
  · apply conditioned_paper_second_moment_of_block_limits M w χ η J
      (fun L => paperCorrelationCutoff σ L)
      (fun L => primesInBlock (Real.exp L) (Real.exp (θ*L)))
      (fun L => Real.exp (θ*L)) b hcut
    · filter_upwards [hdata,hbase] with L hd hk
      exact ⟨hd.1,hk,hd.2.2.2.2.2.2.2.2.1,hd.2.2.2.2.2.2.2.2.2.1⟩
    · exact fun j hj => (hdiag j hj).1
    · exact fun j hj k hk => (hoff j k hj hk).1
  · apply conditioned_paper_second_moment_of_block_limits M w χ η J
      (fun L => paperCorrelationCutoff σ L)
      (fun L => primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2))
      (fun L => Real.exp (θ*L)/2) b hcut
    · filter_upwards [hdata,hbase] with L hd hk
      exact ⟨hd.1,hk,hd.2.2.2.2.2.2.2.2.1,hd.2.2.2.2.2.2.2.2.2.2⟩
    · exact fun j hj => (hdiag j hj).2
    · exact fun j hj k hk => (hoff j k hj hk).2

#print axioms conditioned_paper_second_moment_from_mangoldt
end PrimeShifts
