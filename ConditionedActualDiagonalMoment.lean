module
public import ConditionedDiagonalMomentIdentity
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- The paper-scale conditioned estimate applies to the actual diagonal
moment block, on both full and right-half blocks. -/
theorem conditioned_actual_diagonal_moment_sum (M j : ℕ) (w χ : ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin (j+j)) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (σ ρ σ' κ θ τ : ℝ) (hσ : 0 < σ) (hσρ : σ < ρ) (hρσ' : ρ < σ')
    (hσ'κ : σ' < κ) (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (hmargin : κ+1/2 < τ)
    (hSimplex : ∀ x : Fin (j+j) → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0)
    (hFull : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ' L),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
          Real.exp (θ*L)) * L^(2*((j+j)+5)+3+⌈((2:ℝ)^(j+j))^2⌉₊)) atTop (𝓝 0))
    (hHalf : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ' L),
        maxMangoldtBlockError (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^(2*((j+j)+5)+3+⌈((2:ℝ)^(j+j))^2⌉₊)) atTop (𝓝 0)) :
    ∃ A : 𝓢((Fin (j+j) → ℝ), ℂ), ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (D : ℤ) (b : ℕ) (J : Finset ℤ) (C0 : ℝ),
      1 ≤ D → (D:ℝ) ≤ L^2 →
      (∀ x ∈ J, x ≠ 0) → (∀ x ∈ J, |x| ≤ D) →
      (∀ (d : Fin (j+j) → ℕ), ((truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd j i)) * truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.natAdd j i))):ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L))) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let N := paperCorrelationCutoff σ L
      let scale : ℝ := (((W:ℝ)/(Nat.totient W:ℝ))/L)^j
      0 ≤ C0 →
      (J.card:ℝ)*(((W:ℝ)/(Nat.totient W:ℝ))/L) ≤ C0 →
      |∑ S ∈ J.powersetCard j, (conditionedFixedCorrelation M j j w χ L N (primesInBlock (Real.exp L) (Real.exp (θ*L))) (Real.exp (θ*L)) b S S - scale*(∫ y, A y * repeatedCoordinateKernel (diagonalMomentTuple j S) y).re)| ≤ C0^j*ε ∧
      |∑ S ∈ J.powersetCard j, (conditionedFixedCorrelation M j j w χ L N (primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2)) (Real.exp (θ*L)/2) b S S - scale*(∫ y, A y * repeatedCoordinateKernel (diagonalMomentTuple j S) y).re)| ≤ C0^j*ε := by
  classical
  obtain ⟨A,hcorr⟩ := conditioned_diagonal_moment_sum j F hcompact hsmooth
    σ ρ σ' κ θ τ hσ hσρ hρσ' hσ'κ hτ hτθ hθ hmargin hSimplex hFull hHalf
  refine ⟨A,?_⟩
  intro ε hε
  filter_upwards [hcorr ε hε] with L hc
  intro D b J C0 hD hDL hnz hbound hF W hb hbc N scale hC0 hmass
  let f : (Fin (j+j) → ℕ) → ℝ := fun d =>
    truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd j i)) *
      truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.natAdd j i))
  have hF' : ∀ d, (f d:ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) := by
    intro d
    simpa only [f, Complex.ofReal_mul] using hF d
  have h := hc D f b J C0 hD hDL hnz hbound hF' hb hbc hC0 hmass
  dsimp only [f] at h
  rw [diagonalMoment_error_sum_eq M j w χ L (paperCorrelationCutoff σ L)
    (primesInBlock (Real.exp L) (Real.exp (θ*L))) (Real.exp (θ*L)) b J _ A,
      diagonalMoment_error_sum_eq M j w χ L (paperCorrelationCutoff σ L)
    (primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2)) (Real.exp (θ*L)/2) b J _ A] at h
  exact h

#print axioms conditioned_actual_diagonal_moment_sum
end PrimeShifts
