module
public import CorrelationPrimeTransfer
public import ProgressionMaxError
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- The concrete reduced-class maximum is the sole progression-error input
in the prime-source correlation estimate. -/
theorem simplex_prime_correlation_of_reduced_max_saving {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (σ : ℝ)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∃ C Cpoint Cd : ℝ, ∃ n : ℕ,
      0 ≤ C ∧ 0 ≤ Cpoint ∧ 0 ≤ Cd ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ) (N X Y : ℕ)
      (P : Finset ℕ) (f : (Fin m → ℕ) → ℝ) (M z : ℝ) (k : ℕ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp (σ*L) ≤ N → 0 ≤ M →
      (∀ d, (f d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L))) →
      (∀ d ∈ boundedCorrelationTuples m N, |f d| ≤ M) →
      2 ≤ N → N < X → N ≤ Y → 1 ≤ Real.log N → 1 ≤ z → Cpoint ≤ z →
      Real.log N ≤ z → Real.log (X+Y) ≤ z →
      (∀ p ∈ P, p.Prime ∧ X ≤ p ∧ p ≤ X+Y) →
      (∑ q ∈ squarefreeCorrelationModuli N, maxReducedProgressionError P Y q) ≤
        (Y:ℝ) / z^(2*k+3+⌈((2:ℝ)^m)^2⌉₊) →
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor m h p
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y
      |divisorCorrelation P (boundedCorrelationTuples m N) h f / Y - main.re| ≤
        M * (Real.sqrt Cd / z^k) + C * (Real.log L)^n * (‖scale‖ / Real.sqrt L) := by
  classical
  obtain ⟨W,C,n,hC,hcorr⟩ := simplex_prime_correlation_of_progression_errors F hcompact hsmooth σ hSimplex
  obtain ⟨Cpoint,Cd,hCp,hCd,hsave⟩ := maxReducedProgressionError_weighted_saving m
  refine ⟨W,C,Cpoint,Cd,n,hC,hCp,hCd,?_⟩
  filter_upwards [hcorr] with L hcorrL
  intro h D N X Y P f M z k hD hDexp hshift hDbound hN hM hF hFbound
    hN2 hNX hNY hlog hz hCz hlogz htop hP hsum
  have hY : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hprime : ∀ p ∈ P, p.Prime ∧ N < p := by
    intro p hp
    exact ⟨(hP p hp).1, hNX.trans_le (hP p hp).2.1⟩
  have hAP : ∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
      |logPrimeResidue P q a - (Y:ℝ) / q.totient| ≤ maxReducedProgressionError P Y q := by
    intro q hq a ha hac
    exact reduced_progression_error_le_max P Y q a ha hac
  have hb := hcorrL h D N P f Y M (maxReducedProgressionError P Y)
    hD hDexp hshift hDbound hN hY hM hF hFbound
    (maxReducedProgressionError_nonneg P Y) hprime hAP
  have hs := hsave X Y N P z k hN2 hlog hz hCz hlogz htop hNY hP hsum
  have hs' := mul_le_mul_of_nonneg_left hs hM
  apply hb.trans
  have heq : M * (∑ q ∈ squarefreeCorrelationModuli N,
      (((2 ^ m) ^ q.primeFactors.card : ℕ) : ℝ) * maxReducedProgressionError P Y q) / Y =
      M * ((∑ q ∈ squarefreeCorrelationModuli N,
      (((2 ^ m) ^ q.primeFactors.card : ℕ) : ℝ) * maxReducedProgressionError P Y q) / Y) := by ring
  rw [heq]
  exact add_le_add hs' (le_refl _)

#print axioms simplex_prime_correlation_of_reduced_max_saving
end PrimeShifts
