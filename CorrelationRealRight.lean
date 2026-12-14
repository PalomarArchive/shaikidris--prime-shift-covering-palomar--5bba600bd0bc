module
public import CorrelationRealFull
public import ProgressionHalfBlock
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- Geometry for the exact real-start right-half block. -/
theorem real_right_half_correlation_geometry
    (σ ρ θ τ : ℝ) (hσ : 0 < σ) (hσρ : σ < ρ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1) (hmargin : ρ+1/2 < τ) :
    ∀ᶠ L : ℝ in atTop,
      let N := paperCorrelationCutoff σ L
      let X := Real.exp L + Real.exp (θ*L)/2
      let Y := Real.exp (θ*L)/2
      0 ≤ X ∧ 1 ≤ Y ∧ 2 ≤ N ∧ (N:ℝ) < X ∧ (N:ℝ) ≤ Y ∧
      1 ≤ Real.log N ∧ Real.log N ≤ 2*L ∧
      Real.log (((⌊X⌋₊ + ⌈Y⌉₊ + 1:ℕ):ℝ)) ≤ 2*L := by
  have hN : ∀ᶠ L : ℝ in atTop, (paperCorrelationCutoff σ L:ℝ) ≤ Real.exp (ρ*L) := by
    filter_upwards [real_full_correlation_geometry σ ρ θ τ hσ hσρ hτ hτθ hθ hmargin] with L hg
    exact hg.1
  have hhalf := right_half_block_geometry ρ θ τ hθ hτθ (paperCorrelationCutoff σ) hN
  filter_upwards [hhalf,real_full_correlation_geometry σ ρ θ τ hσ hσρ hτ hτθ hθ hmargin,
    eventually_ge_atTop (2:ℝ)] with L hh hg hL
  let N := paperCorrelationCutoff σ L
  let X := Real.exp L + Real.exp (θ*L)/2
  let Y := Real.exp (θ*L)/2
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hτL : (0:ℝ) ≤ τ*L := by positivity
  have hY : 1 ≤ Y := by
    have h := Real.exp_le_exp.mpr hτL
    have hh' : (1:ℝ) ≤ Real.exp (τ*L) := by simpa using h
    exact hh'.trans hh.2.2.2
  have hNX : (N:ℝ) < X := by
    have h := hg.2.2.1
    dsimp [X]
    have hy := Real.exp_pos (θ*L)
    linarith
  have hNY : (N:ℝ) ≤ Y := by
    have hρτ : ρ ≤ τ := by linarith
    have h := Real.exp_le_exp.mpr (show ρ*L ≤ τ*L by nlinarith)
    exact (hg.1.trans h).trans hh.2.2.2
  have htop : (((⌊X⌋₊ + ⌈Y⌉₊ + 1:ℕ):ℝ)) ≤ 4*Real.exp L := by
    have hf := Nat.floor_le hX
    have hc := (Nat.ceil_lt_add_one (by linarith : 0 ≤ Y)).le
    have hXone : (1:ℝ) ≤ Real.exp L := by
      simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ L by linarith)
    have hsum : X+Y ≤ 2*Real.exp L := hh.2.2.1
    push_cast
    nlinarith
  have htoppos : (0:ℝ) < ((⌊X⌋₊ + ⌈Y⌉₊ + 1:ℕ):ℝ) := by positivity
  have hlogtop : Real.log (((⌊X⌋₊ + ⌈Y⌉₊ + 1:ℕ):ℝ)) ≤ 2*L := by
    have h := Real.log_le_log htoppos htop
    rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (ne_of_gt (Real.exp_pos L)), Real.log_exp] at h
    have hlog4 : Real.log 4 ≤ 2 := by
      have ha := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      have hid : Real.log 4 = 2*Real.log 2 := by
        rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
        ring
      linarith
    linarith
  exact ⟨hX,hY,hg.2.1,hNX,hNY,hg.2.2.2.2.2.1,hg.2.2.2.2.2.2.1,hlogtop⟩

theorem real_right_half_block_correlation_of_mangoldt {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (σ ρ θ τ : ℝ) (hσ : 0 < σ) (hσρ : σ < ρ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1) (hmargin : ρ+1/2 < τ)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0)
    (hMangoldt : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ L),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^(2*(m+2)+3+⌈((2:ℝ)^m)^2⌉₊)) atTop (𝓝 0)) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∃ C Cpoint Cd : ℝ, ∃ n : ℕ,
      0 ≤ C ∧ 0 ≤ Cpoint ∧ 0 ≤ Cd ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ)
      (f : (Fin m → ℕ) → ℝ) (M : ℝ),
      1 ≤ D → (D:ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      0 ≤ M →
      (∀ d, (f d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L))) →
      (∀ d ∈ boundedCorrelationTuples m (paperCorrelationCutoff σ L), |f d| ≤ M) →
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor m h p
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y
      |divisorCorrelation (primesInBlock (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2))
        (boundedCorrelationTuples m (paperCorrelationCutoff σ L)) h f / (Real.exp (θ*L)/2) - main.re| ≤
        (M*Real.sqrt Cd + C*(Real.log L)^n) * (‖scale‖ / Real.sqrt L) := by
  let N := paperCorrelationCutoff σ
  have hN : ∀ᶠ L : ℝ in atTop, (N L:ℝ) ≤ Real.exp (ρ*L) := by
    filter_upwards [real_full_correlation_geometry σ ρ θ τ hσ hσρ hτ hτθ hθ hmargin] with L hg
    exact hg.1
  let k : ℕ := 2*(m+2)+3+⌈((2:ℝ)^m)^2⌉₊
  have hbudget := prime_progression_two_log_budget ρ τ hmargin k N
    (fun L => Real.exp L + Real.exp (θ*L)/2) (fun L => Real.exp (θ*L)/2)
    (right_half_block_geometry ρ θ τ hθ hτθ N hN) hMangoldt
  obtain ⟨W,C,Cpoint,Cd,n,hC,hCp,hCd,hcorr⟩ :=
    real_block_correlation_at_paper_scale F hcompact hsmooth σ hSimplex
  refine ⟨W,C,Cpoint,Cd,n,hC,hCp,hCd,?_⟩
  filter_upwards [hcorr,real_right_half_correlation_geometry σ ρ θ τ hσ hσρ hτ hτθ hθ hmargin,hbudget]
    with L hc hg hb
  intro h D f M hD hDX hshift hDbound hM hF hFbound
  have hcut : Real.exp (σ*L) ≤ (N L:ℝ) := Nat.le_ceil _
  exact hc h D (N L) (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) f M
    hD hDX hshift hDbound hcut hM hF hFbound hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1
    hg.2.2.2.2.1 hg.2.2.2.2.2.1 hg.2.2.2.2.2.2.1 hg.2.2.2.2.2.2.2 hb

#print axioms real_right_half_block_correlation_of_mangoldt

#print axioms real_right_half_correlation_geometry
end PrimeShifts
