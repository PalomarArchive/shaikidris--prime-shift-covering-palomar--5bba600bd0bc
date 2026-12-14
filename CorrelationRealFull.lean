module
public import CorrelationPaperReal
public import CorrelationRoundedFull
public import ProgressionTwoLog
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- Geometry for the manuscript's real-start full block and rounded cutoff. -/
theorem real_full_correlation_geometry
    (σ ρ θ τ : ℝ) (hσ : 0 < σ) (hσρ : σ < ρ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1) (hmargin : ρ+1/2 < τ) :
    ∀ᶠ L : ℝ in atTop,
      let N := paperCorrelationCutoff σ L
      (N:ℝ) ≤ Real.exp (ρ*L) ∧ 2 ≤ N ∧ (N:ℝ) < Real.exp L ∧
      (N:ℝ) ≤ Real.exp (θ*L) ∧ 1 ≤ Real.exp (θ*L) ∧
      1 ≤ Real.log N ∧ Real.log N ≤ 2*L ∧
      Real.log (((⌊Real.exp L⌋₊ + ⌈Real.exp (θ*L)⌉₊ + 1:ℕ):ℝ)) ≤ 2*L := by
  have hσlim : Tendsto (fun L : ℝ => σ*L) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hσ).mpr tendsto_id
  filter_upwards [rounded_full_correlation_geometry σ ρ θ τ hσ hσρ hτ hτθ hθ,
    hσlim.eventually_ge_atTop 1,eventually_ge_atTop (2:ℝ)] with L hg hs hL
  let N := paperCorrelationCutoff σ L
  have hLpos : 0 < L := by linarith
  have hcut : Real.exp (σ*L) ≤ (N:ℝ) := Nat.le_ceil _
  have hNup : (N:ℝ) ≤ Real.exp (ρ*L) := hg.1
  have hρ1 : ρ < 1 := by linarith
  have hρθ : ρ < θ := by linarith
  have hNltX : (N:ℝ) < Real.exp L :=
    lt_of_le_of_lt hNup (Real.exp_lt_exp.mpr (by nlinarith))
  have hNY : (N:ℝ) ≤ Real.exp (θ*L) :=
    hNup.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hexp2 : (2:ℝ) ≤ Real.exp (σ*L) := by
    have h := Real.add_one_le_exp (σ*L)
    nlinarith
  have hN2 : 2 ≤ N := by exact_mod_cast hexp2.trans hcut
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 1 ≤ Real.log N := by
    have hh := Real.log_le_log (Real.exp_pos (σ*L)) hcut
    rw [Real.log_exp] at hh
    linarith
  have hlogup : Real.log N ≤ 2*L := by
    have hh := Real.log_le_log hNpos hNup
    rw [Real.log_exp] at hh
    nlinarith
  have hθpos : 0 < θ := by linarith
  have hYone : (1:ℝ) ≤ Real.exp (θ*L) := by
    simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ θ*L by positivity)
  have hYup : Real.exp (θ*L) ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith)
  have hXone : (1:ℝ) ≤ Real.exp L := by
    simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ L by linarith)
  have htop : (((⌊Real.exp L⌋₊ + ⌈Real.exp (θ*L)⌉₊ + 1:ℕ):ℝ)) ≤ 4*Real.exp L := by
    have hf := Nat.floor_le (Real.exp_pos L).le
    have hc := (Nat.ceil_lt_add_one (Real.exp_pos (θ*L)).le).le
    push_cast
    nlinarith
  have htoppos : (0:ℝ) < ((⌊Real.exp L⌋₊ + ⌈Real.exp (θ*L)⌉₊ + 1:ℕ):ℝ) := by positivity
  have hlogtop : Real.log (((⌊Real.exp L⌋₊ + ⌈Real.exp (θ*L)⌉₊ + 1:ℕ):ℝ)) ≤ 2*L := by
    have hh := Real.log_le_log htoppos htop
    rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (ne_of_gt (Real.exp_pos L)), Real.log_exp] at hh
    have hlog4 : Real.log 4 ≤ 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      have hid : Real.log 4 = 2*Real.log 2 := by
        rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
        ring
      linarith
    linarith
  exact ⟨hNup,hN2,hNltX,hNY,hYone,hlog,hlogup,hlogtop⟩

/-- Uniform correlation on the paper's real-start full block, conditional
only on the displayed Mangoldt saving and test-function hypotheses. -/
theorem real_full_block_correlation_of_mangoldt {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (σ ρ θ τ : ℝ) (hσ : 0 < σ) (hσρ : σ < ρ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1) (hmargin : ρ+1/2 < τ)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0)
    (hMangoldt : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ L),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
          Real.exp (θ*L)) * L^(2*(m+2)+3+⌈((2:ℝ)^m)^2⌉₊)) atTop (𝓝 0)) :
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
      |divisorCorrelation (primesInBlock (Real.exp L) (Real.exp (θ*L)))
        (boundedCorrelationTuples m (paperCorrelationCutoff σ L)) h f / Real.exp (θ*L) - main.re| ≤
        (M*Real.sqrt Cd + C*(Real.log L)^n) * (‖scale‖ / Real.sqrt L) := by
  let N := paperCorrelationCutoff σ
  have hgeom := real_full_correlation_geometry σ ρ θ τ hσ hσρ hτ hτθ hθ hmargin
  have hdata : ∀ᶠ L : ℝ in atTop,
      (N L:ℝ) ≤ Real.exp (ρ*L) ∧ 1 ≤ Real.exp L + Real.exp (θ*L) ∧
        Real.exp L + Real.exp (θ*L) ≤ 2*Real.exp L ∧ Real.exp (τ*L) ≤ Real.exp (θ*L) := by
    filter_upwards [hgeom,eventually_ge_atTop (1:ℝ)] with L hg hL
    have hLpos : 0 < L := by linarith
    have hXone : (1:ℝ) ≤ Real.exp L := by
      simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ L by linarith)
    have hYup : Real.exp (θ*L) ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith)
    have hYlo : Real.exp (τ*L) ≤ Real.exp (θ*L) := Real.exp_le_exp.mpr (by nlinarith)
    exact ⟨hg.1,by have := Real.exp_pos (θ*L); linarith,by linarith,hYlo⟩
  let k : ℕ := 2*(m+2)+3+⌈((2:ℝ)^m)^2⌉₊
  have hbudget := prime_progression_two_log_budget ρ τ hmargin k N
    (fun L => Real.exp L) (fun L => Real.exp (θ*L)) hdata hMangoldt
  obtain ⟨W,C,Cpoint,Cd,n,hC,hCp,hCd,hcorr⟩ :=
    real_block_correlation_at_paper_scale F hcompact hsmooth σ hSimplex
  refine ⟨W,C,Cpoint,Cd,n,hC,hCp,hCd,?_⟩
  filter_upwards [hcorr,hgeom,hbudget] with L hc hg hb
  intro h D f M hD hDX hshift hDbound hM hF hFbound
  have hcut : Real.exp (σ*L) ≤ (N L:ℝ) := Nat.le_ceil _
  exact hc h D (N L) (Real.exp L) (Real.exp (θ*L)) f M hD hDX hshift hDbound hcut hM hF hFbound
    (Real.exp_pos L).le hg.2.2.2.2.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.2.1
    hg.2.2.2.2.2.2.1 hg.2.2.2.2.2.2.2 hb

#print axioms real_full_block_correlation_of_mangoldt

#print axioms real_full_correlation_geometry
end PrimeShifts
