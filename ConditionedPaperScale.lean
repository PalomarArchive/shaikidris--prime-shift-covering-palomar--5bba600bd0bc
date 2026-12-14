module
public import ConditionedPaperBlocks
public import MomentConditionedDiagonalBound
public import CorrelationEqualityPattern
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- The conditioned complex main term and its norm are exactly the real
paper scale times the real Fourier coefficient. -/
theorem conditioned_paper_scale_identity {m : ℕ}
    (A : 𝓢((Fin m → ℝ), ℂ)) (h : Fin m → ℤ) (L : ℝ) (W : ℕ) (hL : 0 < L) :
    let t := (shiftValues h).card
    let scale : ℂ := (L:ℂ)^(-(t:ℤ)) * ((W:ℂ)/(Nat.totient W:ℂ))^t
    let b : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
    ‖scale‖ = b^t ∧
      (scale * ∫ y, A y * repeatedCoordinateKernel h y).re =
        b^t * (∫ y, A y * repeatedCoordinateKernel h y).re := by
  dsimp only
  constructor
  · exact conditioned_scale_norm L W _ hL
  · rw [conditioned_scale_eq_real]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The conditioned (A.9) form on both exact real blocks, with one
pattern-dependent coefficient and real paper scale. -/
theorem conditioned_paper_blocks_with_real_scale {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (σ ρ σ' κ θ τ : ℝ) (hσ : 0 < σ) (hσρ : σ < ρ) (hρσ' : ρ < σ')
    (hσ'κ : σ' < κ) (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (hmargin : κ+1/2 < τ)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0)
    (hFull : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ' L),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
          Real.exp (θ*L)) * L^(2*(m+5)+3+⌈((2:ℝ)^m)^2⌉₊)) atTop (𝓝 0))
    (hHalf : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ' L),
        maxMangoldtBlockError (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^(2*(m+5)+3+⌈((2:ℝ)^m)^2⌉₊)) atTop (𝓝 0)) :
    ∃ A : 𝓢((Fin m → ℝ), ℂ), ∃ C Cd : ℝ, 0 ≤ C ∧ 0 ≤ Cd ∧
      (∀ h g : Fin m → ℤ, (∀ i j, h i = h j ↔ g i = g j) →
        (shiftValues h).card = (shiftValues g).card ∧
        (∫ y, A y * repeatedCoordinateKernel h y).re = (∫ y, A y * repeatedCoordinateKernel g y).re) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (h : Fin m → ℤ) (D : ℤ) (f : (Fin m → ℕ) → ℝ) (b : ℕ),
      1 ≤ D → (D:ℝ) ≤ L^2 → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      (∀ d, (f d:ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L))) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let N := paperCorrelationCutoff σ L
      let T := (boundedCorrelationTuples m N).filter (fun d => ∀ i, (d i).Coprime W)
      let bscale : ℝ := (((W:ℝ)/(Nat.totient W:ℝ))/L)^(shiftValues h).card
      let main : ℝ := bscale * (∫ y, A y * repeatedCoordinateKernel h y).re
      |divisorCorrelation ((primesInBlock (Real.exp L) (Real.exp (θ*L))).filter (fun p => p % W = b)) T h f /
        (Real.exp (θ*L)/(Nat.totient W:ℝ)) - main| ≤ bscale*ε ∧
      |divisorCorrelation ((primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2)).filter (fun p => p % W = b)) T h f /
        ((Real.exp (θ*L)/2)/(Nat.totient W:ℝ)) - main| ≤ bscale*ε := by
  obtain ⟨A,C,Cd,hC,hCd,hcorr⟩ := conditioned_paper_blocks_of_mangoldt
    F hcompact hsmooth σ ρ σ' κ θ τ hσ hσρ hρσ' hσ'κ hτ hτθ hθ hmargin hSimplex hFull hHalf
  refine ⟨A,C,Cd,hC,hCd,?_,?_⟩
  · intro h g hp
    exact ⟨shiftValues_card_eq_of_pattern h g hp,
      congrArg Complex.re (kernelCoefficient_eq_of_pattern volume A h g hp)⟩
  · intro ε hε
    filter_upwards [hcorr ε hε,eventually_gt_atTop (0:ℝ)] with L hc hL
    intro h D f b hD hDL hshift hDbound hF W hb hbc
    have hh := hc h D f b hD hDL hshift hDbound hF hb hbc
    dsimp only at hh ⊢
    rw [conditioned_scale_norm L W _ hL, conditioned_scale_eq_real] at hh
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hh

#print axioms conditioned_paper_blocks_with_real_scale

#print axioms conditioned_paper_scale_identity
end PrimeShifts
