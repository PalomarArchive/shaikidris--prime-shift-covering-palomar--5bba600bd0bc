module
public import CorrelationPaperPrimeBlock
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- Actual-block paper-scale correlation from a Mangoldt progression saving,
with the prime-power loss discharged under the strict exponent margin. -/
theorem simplex_prime_block_correlation_of_mangoldt_saving {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (σ ρ θ : ℝ) (hmargin : ρ + 1/2 < θ)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0)
    (N Y : ℝ → ℕ)
    (hdata : ∀ᶠ L : ℝ in atTop,
      (N L:ℝ) ≤ Real.exp (ρ*L) ∧ 1 ≤ Real.exp L + (Y L:ℝ) ∧
        Real.exp L + (Y L:ℝ) ≤ 2*Real.exp L ∧ Real.exp (θ*L) ≤ (Y L:ℝ))
    (hMangoldt : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (N L),
        maxMangoldtBlockError (Real.exp L) (Y L:ℝ) q) / (Y L:ℝ)) *
        L^(2*(m+2)+3+⌈((2:ℝ)^m)^2⌉₊)) atTop (𝓝 0)) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∃ C Cpoint Cd : ℝ, ∃ n : ℕ,
      0 ≤ C ∧ 0 ≤ Cpoint ∧ 0 ≤ Cd ∧
      ∀ᶠ X : ℕ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ)
      (f : (Fin m → ℕ) → ℝ) (M : ℝ),
      1 ≤ D → D ≤ X → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp (σ*Real.log X) ≤ N (Real.log X) → 0 ≤ M →
      (∀ d, (f d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/Real.log X))) →
      (∀ d ∈ boundedCorrelationTuples m (N (Real.log X)), |f d| ≤ M) →
      2 ≤ N (Real.log X) → N (Real.log X) < X →
      N (Real.log X) ≤ Y (Real.log X) → Y (Real.log X) ≤ X →
      1 ≤ Real.log (N (Real.log X)) →
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor m h p
      let scale : ℂ := (Real.log X:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y
      |divisorCorrelation (primesInBlock X (Y (Real.log X)))
        (boundedCorrelationTuples m (N (Real.log X))) h f / (Y (Real.log X):ℝ) - main.re| ≤
        (M*Real.sqrt Cd + C*(Real.log (Real.log X))^n) * (‖scale‖ / Real.sqrt (Real.log X)) := by
  let k : ℕ := 2*(m+2)+3+⌈((2:ℝ)^m)^2⌉₊
  have hbudget := prime_progression_two_log_budget ρ θ hmargin k N
    (fun L => Real.exp L) (fun L => (Y L:ℝ)) hdata hMangoldt
  obtain ⟨W,C,Cpoint,Cd,n,hC,hCp,hCd,hcorr⟩ :=
    simplex_prime_block_correlation_of_prime_saving F hcompact hsmooth σ hSimplex
  refine ⟨W,C,Cpoint,Cd,n,hC,hCp,hCd,?_⟩
  have hlim : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hcorr,hlim.eventually hbudget,eventually_ge_atTop (2:ℕ)] with X hc hb hX
  intro h D f M hD hDX hshift hDbound hN hM hF hFbound hN2 hNX hNY hYX hlog
  have hXpos : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hb' : (∑ q ∈ squarefreeCorrelationModuli (N (Real.log X)),
      maxReducedProgressionError (primesInBlock X (Y (Real.log X))) (Y (Real.log X)) q) ≤
      (Y (Real.log X):ℝ)/(2*Real.log X)^k := by
    simpa only [Real.exp_log hXpos] using hb
  exact hc h D (N (Real.log X)) (Y (Real.log X)) f M hD hDX hshift hDbound hN hM hF hFbound
    hN2 hNX hNY hYX hlog hb'

#print axioms simplex_prime_block_correlation_of_mangoldt_saving
end PrimeShifts
