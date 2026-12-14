module
public import ConditionedDiagonalTupleFamily
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- The conditioned paper-scale estimate summed over the actual diagonal
j-subsets of the moment expansion, on both full and right-half blocks. -/
theorem conditioned_diagonal_moment_sum (j : ℕ)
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
      ∀ (D : ℤ) (f : (Fin (j+j) → ℕ) → ℝ) (b : ℕ) (J : Finset ℤ) (C0 : ℝ),
      1 ≤ D → (D:ℝ) ≤ L^2 →
      (∀ x ∈ J, x ≠ 0) → (∀ x ∈ J, |x| ≤ D) →
      (∀ d, (f d:ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L))) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let N := paperCorrelationCutoff σ L
      let T := (boundedCorrelationTuples (j+j) N).filter (fun d => ∀ i, (d i).Coprime W)
      let scale : ℝ := (((W:ℝ)/(Nat.totient W:ℝ))/L)^j
      0 ≤ C0 →
      (J.card:ℝ)*(((W:ℝ)/(Nat.totient W:ℝ))/L) ≤ C0 →
      |∑ S ∈ J.powersetCard j, (divisorCorrelation ((primesInBlock (Real.exp L) (Real.exp (θ*L))).filter (fun p => p % W = b)) T (diagonalMomentTuple j S) f /
        (Real.exp (θ*L)/(Nat.totient W:ℝ)) - scale*(∫ y, A y * repeatedCoordinateKernel (diagonalMomentTuple j S) y).re)| ≤ C0^j*ε ∧
      |∑ S ∈ J.powersetCard j, (divisorCorrelation ((primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2)).filter (fun p => p % W = b)) T (diagonalMomentTuple j S) f /
        ((Real.exp (θ*L)/2)/(Nat.totient W:ℝ)) - scale*(∫ y, A y * repeatedCoordinateKernel (diagonalMomentTuple j S) y).re)| ≤ C0^j*ε := by
  classical
  obtain ⟨A,hcorr⟩ := conditioned_paper_fixed_order_sum_of_mass
    F hcompact hsmooth σ ρ σ' κ θ τ hσ hσρ hρσ' hσ'κ hτ hτθ hθ hmargin hSimplex hFull hHalf
  refine ⟨A,?_⟩
  intro ε hε
  filter_upwards [hcorr ε hε] with L hc
  intro D f b J C0 hD hDL hnz hbound hF W hb hbc N T scale hC0 hmass
  have hsize : ((diagonalMomentFamily J j).card:ℝ) ≤ (J.card:ℝ)^j := by
    exact_mod_cast diagonalMomentFamily_card_le J j
  have h := hc (diagonalMomentFamily J j) j D f b J C0 hD hDL
    (diagonalMomentFamily_shifts J j D hnz hbound) hF hb hbc hsize hC0 hmass
  simpa only [diagonalMomentFamily, Finset.sum_image (diagonalMomentTuple_injOn J j)] using h

#print axioms conditioned_diagonal_moment_sum
end PrimeShifts
