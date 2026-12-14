module
public import CorrelationPaperMax
public import ProgressionTwoLog
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- Paper-scale prime-source correlation on the actual integer block. The
only discrepancy input is the summed prime-progression discrepancy. -/
theorem simplex_prime_block_correlation_of_prime_saving {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (σ : ℝ)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∃ C Cpoint Cd : ℝ, ∃ n : ℕ,
      0 ≤ C ∧ 0 ≤ Cpoint ∧ 0 ≤ Cd ∧
      ∀ᶠ X : ℕ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ) (N Y : ℕ)
      (f : (Fin m → ℕ) → ℝ) (M : ℝ),
      1 ≤ D → D ≤ X → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp (σ*Real.log X) ≤ N → 0 ≤ M →
      (∀ d, (f d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/Real.log X))) →
      (∀ d ∈ boundedCorrelationTuples m N, |f d| ≤ M) →
      2 ≤ N → N < X → N ≤ Y → Y ≤ X → 1 ≤ Real.log N →
      (∑ q ∈ squarefreeCorrelationModuli N,
        maxReducedProgressionError (primesInBlock X Y) Y q) ≤
        (Y:ℝ) / (2*Real.log X)^(2*(m+2)+3+⌈((2:ℝ)^m)^2⌉₊) →
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor m h p
      let scale : ℂ := (Real.log X:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y
      |divisorCorrelation (primesInBlock X Y) (boundedCorrelationTuples m N) h f / Y - main.re| ≤
        (M*Real.sqrt Cd + C*(Real.log (Real.log X))^n) * (‖scale‖ / Real.sqrt (Real.log X)) := by
  obtain ⟨W,C,Cpoint,Cd,n,hC,hCp,hCd,hcorr⟩ :=
    simplex_prime_correlation_max_at_paper_scale F hcompact hsmooth σ hSimplex
  refine ⟨W,C,Cpoint,Cd,n,hC,hCp,hCd,?_⟩
  have hlim : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually hcorr,eventually_ge_atTop (2:ℕ)] with X hc hX
  intro h D N Y f M hD hDX hshift hDbound hN hM hF hFbound hN2 hNX hNY hYX hlog hsource
  have hXreal : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hXpos : (0:ℝ) < X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlogN : Real.log N ≤ 2*Real.log X := by
    have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hNXreal : (N:ℝ) ≤ X := by exact_mod_cast hNX.le
    have hh := Real.log_le_log hNpos hNXreal
    linarith
  have htop : Real.log ((X+Y:ℕ):ℝ) ≤ 2*Real.log X := by
    have hXY : ((X+Y:ℕ):ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast (show X+Y ≤ 2*X by omega)
    have hh := Real.log_le_log (by positivity : (0:ℝ) < (X+Y:ℕ)) hXY
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt hXpos)] at hh
    have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hXreal
    linarith
  have hprime : ∀ p ∈ primesInBlock X Y, p.Prime ∧ X ≤ p ∧ p ≤ X+Y := by
    intro p hp
    simp only [primesInBlock, ← Nat.cast_add, Nat.floor_natCast, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact ⟨hp.2,hp.1.1.le,hp.1.2⟩
  apply hc h D N X Y (primesInBlock X Y) f M hD ?_ hshift hDbound hN hM hF hFbound
    hN2 hNX hNY hlog hlogN (by simpa only [Nat.cast_add] using htop) hprime hsource
  simpa [Real.exp_log hXpos] using (show (D:ℝ) ≤ X by exact_mod_cast hDX)

#print axioms simplex_prime_block_correlation_of_prime_saving
end PrimeShifts
