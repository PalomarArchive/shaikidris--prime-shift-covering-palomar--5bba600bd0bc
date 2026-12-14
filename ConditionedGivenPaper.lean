module
public import ConditionedGivenReal
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

theorem conditioned_paper_blocks_of_mangoldt_given {m : ℕ}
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
    ∃ C Cd : ℝ, 0 ≤ C ∧ 0 ≤ Cd ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (h : Fin m → ℤ) (D : ℤ) (f : (Fin m → ℕ) → ℝ) (b : ℕ),
      1 ≤ D → (D:ℝ) ≤ L^2 → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      (∀ d, (f d:ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L))) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let N := paperCorrelationCutoff σ L
      let T := (boundedCorrelationTuples m N).filter (fun d => ∀ i, (d i).Coprime W)
      let B : ℂ := ((W:ℂ)/(Nat.totient W:ℂ))^(shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*B) * ∫ y, A y * repeatedCoordinateKernel h y
      |divisorCorrelation ((primesInBlock (Real.exp L) (Real.exp (θ*L))).filter (fun p => p % W = b)) T h f /
        (Real.exp (θ*L)/(Nat.totient W:ℝ)) - main.re| ≤ ‖scale*B‖*ε ∧
      |divisorCorrelation ((primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2)).filter (fun p => p % W = b)) T h f /
        ((Real.exp (θ*L)/2)/(Nat.totient W:ℝ)) - main.re| ≤ ‖scale*B‖*ε := by
  have hσ' : 0 < σ' := by linarith
  have hmarginρ : ρ+1/2 < τ := by linarith
  let N := paperCorrelationCutoff σ
  let K := paperCorrelationCutoff σ'
  let k : ℕ := 2*(m+5)+3+⌈((2:ℝ)^m)^2⌉₊
  have hgeoN := real_full_correlation_geometry σ ρ θ τ hσ hσρ hτ hτθ hθ hmarginρ
  have hgeoK := real_full_correlation_geometry σ' κ θ τ hσ' hσ'κ hτ hτθ hθ hmargin
  have hrightN := real_right_half_correlation_geometry σ ρ θ τ hσ hσρ hτ hτθ hθ hmarginρ
  have hrightK := real_right_half_correlation_geometry σ' κ θ τ hσ' hσ'κ hτ hτθ hθ hmargin
  have hK : ∀ᶠ L : ℝ in atTop, (K L:ℝ) ≤ Real.exp (κ*L) := by
    filter_upwards [hgeoK] with L hg
    exact hg.1
  have hfulldata : ∀ᶠ L : ℝ in atTop,
      (K L:ℝ) ≤ Real.exp (κ*L) ∧ 1 ≤ Real.exp L + Real.exp (θ*L) ∧
        Real.exp L + Real.exp (θ*L) ≤ 2*Real.exp L ∧ Real.exp (τ*L) ≤ Real.exp (θ*L) := by
    filter_upwards [hK,eventually_ge_atTop (1:ℝ)] with L hk hL
    have hx : (1:ℝ) ≤ Real.exp L := by
      simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ L by linarith)
    have hy : Real.exp (θ*L) ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith)
    have hl : Real.exp (τ*L) ≤ Real.exp (θ*L) := Real.exp_le_exp.mpr (by nlinarith)
    exact ⟨hk,by have := Real.exp_pos (θ*L); linarith,by linarith,hl⟩
  have hbfull := prime_progression_two_log_budget κ τ hmargin k K
    (fun L => Real.exp L) (fun L => Real.exp (θ*L)) hfulldata hFull
  have hbhalf := prime_progression_two_log_budget κ τ hmargin k K
    (fun L => Real.exp L+Real.exp (θ*L)/2) (fun L => Real.exp (θ*L)/2)
    (right_half_block_geometry κ θ τ hθ hτθ K hK) hHalf
  have hNW := paper_conditioned_cutoff_fits σ ρ σ' θ τ hσ hσρ hρσ' hτ hτθ hθ
  obtain ⟨C,Cd,hC,hCd,hcorr⟩ := conditioned_real_correlation_relative_o_given F A hrep hcompact hsmooth σ hSimplex
  refine ⟨C,Cd,hC,hCd,?_⟩
  intro ε hε
  filter_upwards [hcorr ε hε,hgeoN,hgeoK,hrightN,hrightK,hbfull,hbhalf,hNW] with L hc hn hk rn rk bf bh hnW
  intro h D f b hD hDL hshift hDbound hF W hb hbc
  have hcut : Real.exp (σ*L) ≤ (N L:ℝ) := Nat.le_ceil _
  have hpfull : ∀ p ∈ primesInBlock (Real.exp L) (Real.exp (θ*L)),
      p.Prime ∧ Real.exp L ≤ p ∧ (p:ℝ) ≤ Real.exp L+Real.exp (θ*L) :=
    fun p hp => prime_in_real_block_bounds _ _ (Real.exp_pos _).le (Real.exp_pos _).le p hp
  have hphalf : ∀ p ∈ primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2),
      p.Prime ∧ Real.exp L+Real.exp (θ*L)/2 ≤ p ∧ (p:ℝ) ≤
        (Real.exp L+Real.exp (θ*L)/2)+(Real.exp (θ*L)/2) :=
    fun p hp => prime_in_real_block_bounds _ _ (by positivity) (by positivity) p hp
  have h1 := hc h D (N L) (K L) (Real.exp L) (Real.exp (θ*L))
    (primesInBlock (Real.exp L) (Real.exp (θ*L))) f b hD hDL hshift hDbound hcut hF
    (Real.exp_pos L).le hk.2.2.2.2.1 hk.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2.1 hk.2.2.2.2.2.2.2
    hk.2.2.2.1 hn.2.2.1 hpfull hnW hb hbc bf
  have h2 := hc h D (N L) (K L) (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2)
    (primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2)) f b hD hDL hshift hDbound hcut hF
    rk.1 rk.2.1 rk.2.2.1 rk.2.2.2.2.2.1 rk.2.2.2.2.2.2.1 rk.2.2.2.2.2.2.2
    rk.2.2.2.2.1 rn.2.2.2.1 hphalf hnW hb hbc bh
  exact ⟨h1,h2⟩



theorem conditioned_paper_blocks_with_real_scale_given {m : ℕ}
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
    ∃ C Cd : ℝ, 0 ≤ C ∧ 0 ≤ Cd ∧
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
  obtain ⟨C,Cd,hC,hCd,hcorr⟩ := conditioned_paper_blocks_of_mangoldt_given
    F A hrep hcompact hsmooth σ ρ σ' κ θ τ hσ hσρ hρσ' hσ'κ hτ hτθ hθ hmargin hSimplex hFull hHalf
  refine ⟨C,Cd,hC,hCd,?_,?_⟩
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



theorem conditioned_paper_fixed_order_sum_given {m : ℕ}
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
  obtain ⟨C,Cd,hC,hCd,hpattern,hcorr⟩ := conditioned_paper_blocks_with_real_scale_given
    F A hrep hcompact hsmooth σ ρ σ' κ θ τ hσ hσρ hρσ' hσ'κ hτ hτθ hθ hmargin hSimplex hFull hHalf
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



end PrimeShifts
