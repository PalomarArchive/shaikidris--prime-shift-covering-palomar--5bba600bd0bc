module
public import ConditionedDiagonalGivenSquare
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped Topology SchwartzMap ContDiff

/-- The actual conditioned diagonal moment has the explicit square-integral
main term on both paper blocks, under the displayed progression savings. -/
theorem conditioned_diagonal_moment_square (M j : ℕ) (w χ : ℝ → ℝ)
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
          (Real.exp (θ*L)/2)) * L^(2*((j+j)+5)+3+⌈((2:ℝ)^(j+j))^2⌉₊)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (D : ℤ) (b : ℕ) (J : Finset ℤ) (C0 : ℝ),
      1 ≤ D → (D:ℝ) ≤ L^2 →
      (∀ x ∈ J, x ≠ 0) → (∀ x ∈ J, |x| ≤ D) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let N := paperCorrelationCutoff σ L
      let scale : ℝ := (((W:ℝ)/(Nat.totient W:ℝ))/L)^j
      0 ≤ C0 →
      (J.card:ℝ)*(((W:ℝ)/(Nat.totient W:ℝ))/L) ≤ C0 →
      |∑ S ∈ J.powersetCard j, (conditionedFixedCorrelation M j j w χ L N (primesInBlock (Real.exp L) (Real.exp (θ*L))) (Real.exp (θ*L)) b S S - scale*(∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)), (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ))| ≤ C0^j*ε ∧
      |∑ S ∈ J.powersetCard j, (conditionedFixedCorrelation M j j w χ L N (primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2)) (Real.exp (θ*L)/2) b S S - scale*(∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)), (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ))| ≤ C0^j*ε := by
  classical
  obtain ⟨F,Z,hF,hFc,hmatch,hFs,hrep,hl,hright⟩ :=
    truncatedSimplex_paired_correlation_faces M j j w χ η r hη hr hw hwcompact hχ hcut hvanish
  have hsimplex : ∀ x : Fin (j+j) → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0 := by
    intro x hx hsum
    exact hFs x hx (by linarith)
  have hcanonical := paired_orthant_match_canonical M j j w χ F hmatch
  have horthant : ∀ v : Fin (j+j) → ℝ, (∀ q, 0 ≤ v q) → F (WithLp.toLp 2 v) =
      ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => v (Fin.castAdd j q)) *
        orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => v (Fin.natAdd j q)) : ℝ) : ℂ) := by
    intro v hv
    simpa only [orthantCumulative, ← integral_complex_ofReal, apply_ite,
      Complex.ofReal_zero, Complex.ofReal_mul] using hmatch v hv
  have hsquare (S : Finset ℤ) (hs : S.card = j) :
      (∫ y, Z y * repeatedCoordinateKernel (diagonalMomentTuple j S) y) =
      ((∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
        (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ) : ℂ) := by
    simp only [diagonalMomentTuple, dite_eq_left hs]
    exact conditioned_diagonal_given_weight_square M j w χ η r hw hwcompact hχ hcut hvanish
      F Z hF hrep horthant (S.orderEmbOfFin hs) (S.orderEmbOfFin hs).injective
  have hc := conditioned_actual_diagonal_moment_sum_given M j w χ F Z hrep hFc hF
    σ ρ σ' κ θ τ hσ hσρ hρσ' hσ'κ hτ hτθ hθ hmargin hsimplex hFull hHalf
  intro ε hε
  filter_upwards [hc ε hε,eventually_gt_atTop (0:ℝ)] with L hL hLpos
  intro D b J C0 hD hDL hnz hbound W hb hbc N scale hC0 hmass
  have hfm : ∀ d : Fin (j+j) → ℕ,
      ((truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd j i)) *
        truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.natAdd j i))):ℂ) =
        F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) := by
    intro d
    exact (hcanonical L hLpos d).symm
  have hh := hL D b J C0 hD hDL hnz hbound hfm hb hbc hC0 hmass
  have heq : ∀ S ∈ J.powersetCard j,
      (∫ y, Z y * repeatedCoordinateKernel (diagonalMomentTuple j S) y).re =
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ) := by
    intro S hS
    rw [hsquare S (Finset.mem_powersetCard.mp hS).2]
    simp only [Complex.ofReal_re]
  have hsum (P : Finset ℕ) (Y : ℝ) :
      (∑ S ∈ J.powersetCard j,
        (conditionedFixedCorrelation M j j w χ L (paperCorrelationCutoff σ L) P Y b S S -
          (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^j *
            (∫ y, Z y * repeatedCoordinateKernel (diagonalMomentTuple j S) y).re)) =
      (∑ S ∈ J.powersetCard j,
        (conditionedFixedCorrelation M j j w χ L (paperCorrelationCutoff σ L) P Y b S S -
          (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^j *
            (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
              (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ))) := by
    apply Finset.sum_congr rfl
    intro S hS
    rw [heq S hS]
  rw [hsum _ _, hsum _ _] at hh
  exact hh

#print axioms conditioned_diagonal_moment_square
end PrimeShifts
