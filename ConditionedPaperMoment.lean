module
public import ConditionedPaperScale
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- A uniform conditioned correlation estimate sums over any finite family
of a fixed number of distinct shifts, provided the displayed family-size
budget holds. Both exact real blocks share the same coefficient. -/
theorem conditioned_paper_fixed_order_sum {m : ℕ}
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
    ∃ A : 𝓢((Fin m → ℝ), ℂ), ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (Q : Finset (Fin m → ℤ)) (j : ℕ) (D : ℤ) (f : (Fin m → ℕ) → ℝ) (b : ℕ) (B : ℝ),
      1 ≤ D → (D:ℝ) ≤ L^2 →
      (∀ h ∈ Q, (∀ i, h i ≠ 0) ∧ (∀ i, |h i| ≤ D) ∧ (shiftValues h).card = j) →
      (∀ d, (f d:ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L))) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let N := paperCorrelationCutoff σ L
      let T := (boundedCorrelationTuples m N).filter (fun d => ∀ i, (d i).Coprime W)
      let scale : ℝ := (((W:ℝ)/(Nat.totient W:ℝ))/L)^j
      (Q.card:ℝ)*scale ≤ B →
      |∑ h ∈ Q, (divisorCorrelation ((primesInBlock (Real.exp L) (Real.exp (θ*L))).filter (fun p => p % W = b)) T h f /
        (Real.exp (θ*L)/(Nat.totient W:ℝ)) - scale*(∫ y, A y * repeatedCoordinateKernel h y).re)| ≤ B*ε ∧
      |∑ h ∈ Q, (divisorCorrelation ((primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2)).filter (fun p => p % W = b)) T h f /
        ((Real.exp (θ*L)/2)/(Nat.totient W:ℝ)) - scale*(∫ y, A y * repeatedCoordinateKernel h y).re)| ≤ B*ε := by
  classical
  obtain ⟨A,C,Cd,hC,hCd,hpattern,hcorr⟩ := conditioned_paper_blocks_with_real_scale
    F hcompact hsmooth σ ρ σ' κ θ τ hσ hσρ hρσ' hσ'κ hτ hτθ hθ hmargin hSimplex hFull hHalf
  refine ⟨A,?_⟩
  intro ε hε
  filter_upwards [hcorr ε hε] with L hc
  intro Q j D f b B hD hDL hshifts hF W hb hbc N T scale hbudget
  have hpoint : ∀ h ∈ Q,
      |divisorCorrelation ((primesInBlock (Real.exp L) (Real.exp (θ*L))).filter (fun p => p % W = b)) T h f /
        (Real.exp (θ*L)/(Nat.totient W:ℝ)) - scale*(∫ y, A y * repeatedCoordinateKernel h y).re| ≤ scale*ε ∧
      |divisorCorrelation ((primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2)).filter (fun p => p % W = b)) T h f /
        ((Real.exp (θ*L)/2)/(Nat.totient W:ℝ)) - scale*(∫ y, A y * repeatedCoordinateKernel h y).re| ≤ scale*ε := by
    intro h hh
    obtain ⟨hnz,hbound,hcard⟩ := hshifts h hh
    have hcorr' := hc h D f b hD hDL hnz hbound hF hb hbc
    dsimp only at hcorr'
    rw [hcard] at hcorr'
    exact hcorr'
  have hsum (e : (Fin m → ℤ) → ℝ) (he : ∀ h ∈ Q, |e h| ≤ scale*ε) :
      |∑ h ∈ Q, e h| ≤ B*ε := by
    calc
      _ ≤ ∑ h ∈ Q, |e h| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _h ∈ Q, scale*ε := Finset.sum_le_sum he
      _ = ((Q.card:ℝ)*scale)*ε := by simp; ring
      _ ≤ B*ε := mul_le_mul_of_nonneg_right hbudget hε.le
  constructor
  · exact hsum _ (fun h hh => (hpoint h hh).1)
  · exact hsum _ (fun h hh => (hpoint h hh).2)

/-- The manuscript shift-mass bound supplies the fixed-order family budget. -/
theorem conditioned_paper_fixed_order_sum_of_mass {m : ℕ}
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
    ∃ A : 𝓢((Fin m → ℝ), ℂ), ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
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
  obtain ⟨A,hcorr⟩ := conditioned_paper_fixed_order_sum
    F hcompact hsmooth σ ρ σ' κ θ τ hσ hσρ hρσ' hσ'κ hτ hτθ hθ hmargin hSimplex hFull hHalf
  refine ⟨A,?_⟩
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

#print axioms conditioned_paper_fixed_order_sum_of_mass

#print axioms conditioned_paper_fixed_order_sum
end PrimeShifts
