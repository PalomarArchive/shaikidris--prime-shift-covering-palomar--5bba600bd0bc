module
public import ConditionedGivenPaper
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

theorem conditioned_paper_fixed_order_sum_of_mass_given {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (A : 𝓢((Fin m → ℝ), ℂ)) (hrep : CorrelationDampedRep F A)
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
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (Q : Finset (Fin m → ℤ)) (j : ℕ) (D : ℤ) (f : (Fin m → ℕ) → ℝ) (b : ℕ) (J : Finset ℤ) (C0 : ℝ),
      1 ≤ D → (D:ℝ) ≤ L^2 →
      (∀ h ∈ Q, (∀ i, h i ≠ 0) ∧ (∀ i, |h i| ≤ D) ∧ (shiftValues h).card = j) →
      (∀ d, (f d:ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L))) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let N := paperCorrelationCutoff σ L
      let T := (boundedCorrelationTuples m N).filter (fun d => ∀ i, (d i).Coprime W)
      let scale : ℝ := (((W:ℝ)/(Nat.totient W:ℝ))/L)^j
      (Q.card:ℝ) ≤ (J.card:ℝ)^j → 0 ≤ C0 →
      (J.card:ℝ)*(((W:ℝ)/(Nat.totient W:ℝ))/L) ≤ C0 →
      |∑ h ∈ Q, (divisorCorrelation ((primesInBlock (Real.exp L) (Real.exp (θ*L))).filter (fun p => p % W = b)) T h f /
        (Real.exp (θ*L)/(Nat.totient W:ℝ)) - scale*(∫ y, A y * repeatedCoordinateKernel h y).re)| ≤ C0^j*ε ∧
      |∑ h ∈ Q, (divisorCorrelation ((primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2)).filter (fun p => p % W = b)) T h f /
        ((Real.exp (θ*L)/2)/(Nat.totient W:ℝ)) - scale*(∫ y, A y * repeatedCoordinateKernel h y).re)| ≤ C0^j*ε := by
  classical
  have hcorr := conditioned_paper_fixed_order_sum_given
    F A hrep hcompact hsmooth σ ρ σ' κ θ τ hσ hσρ hρσ' hσ'κ hτ hτθ hθ hmargin hSimplex hFull hHalf
  intro ε hε
  filter_upwards [hcorr ε hε,eventually_gt_atTop (0:ℝ)] with L hc hL
  intro Q j D f b J C0 hD hDL hshifts hF W hb hbc N T scale hsize hC0 hmass
  let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hcard : 0 ≤ (J.card:ℝ) := by positivity
  have hbudget : (Q.card:ℝ)*scale ≤ C0^j := by
    change (Q.card:ℝ)*d^j ≤ C0^j
    calc
      _ ≤ (J.card:ℝ)^j*d^j := mul_le_mul_of_nonneg_right hsize (pow_nonneg hd _)
      _ = ((J.card:ℝ)*d)^j := by rw [mul_pow]
      _ ≤ C0^j := pow_le_pow_left₀ (mul_nonneg hcard hd) hmass _
  exact hc Q j D f b (C0^j) hD hDL hshifts hF hb hbc hbudget



theorem conditioned_diagonal_moment_sum_given (j : ℕ)
    (F : EuclideanSpace ℝ (Fin (j+j)) → ℂ)
    (A : 𝓢((Fin (j+j) → ℝ), ℂ)) (hrep : CorrelationDampedRep F A)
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
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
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
  have hcorr := conditioned_paper_fixed_order_sum_of_mass_given
    F A hrep hcompact hsmooth σ ρ σ' κ θ τ hσ hσρ hρσ' hσ'κ hτ hτθ hθ hmargin hSimplex hFull hHalf
  intro ε hε
  filter_upwards [hcorr ε hε] with L hc
  intro D f b J C0 hD hDL hnz hbound hF W hb hbc N T scale hC0 hmass
  have hsize : ((diagonalMomentFamily J j).card:ℝ) ≤ (J.card:ℝ)^j := by
    exact_mod_cast diagonalMomentFamily_card_le J j
  have h := hc (diagonalMomentFamily J j) j D f b J C0 hD hDL
    (diagonalMomentFamily_shifts J j D hnz hbound) hF hb hbc hsize hC0 hmass
  simpa only [diagonalMomentFamily, Finset.sum_image (diagonalMomentTuple_injOn J j)] using h



theorem conditioned_actual_diagonal_moment_sum_given (M j : ℕ) (w χ : ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin (j+j)) → ℂ)
    (A : 𝓢((Fin (j+j) → ℝ), ℂ)) (hrep : CorrelationDampedRep F A)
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
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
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
  have hcorr := conditioned_diagonal_moment_sum_given j F A hrep hcompact hsmooth
    σ ρ σ' κ θ τ hσ hσρ hρσ' hσ'κ hτ hτθ hθ hmargin hSimplex hFull hHalf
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


end PrimeShifts
