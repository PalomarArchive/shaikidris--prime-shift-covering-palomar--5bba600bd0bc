module
public import CorrelationPrimeMaxSaving
public import ProgressionMaxError
public import CorrelationScale
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- The reduced-class maximum yields the paper-scale uniform correlation error
under the explicit short-interval saving hypothesis. -/
theorem simplex_prime_correlation_max_at_paper_scale {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (σ : ℝ)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∃ C Cpoint Cd : ℝ, ∃ n : ℕ,
      0 ≤ C ∧ 0 ≤ Cpoint ∧ 0 ≤ Cd ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ) (N X Y : ℕ)
      (P : Finset ℕ) (f : (Fin m → ℕ) → ℝ) (M : ℝ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp (σ*L) ≤ N → 0 ≤ M →
      (∀ d, (f d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L))) →
      (∀ d ∈ boundedCorrelationTuples m N, |f d| ≤ M) →
      2 ≤ N → N < X → N ≤ Y → 1 ≤ Real.log N →
      Real.log N ≤ 2*L → Real.log (X+Y) ≤ 2*L →
      (∀ p ∈ P, p.Prime ∧ X ≤ p ∧ p ≤ X+Y) →
      (∑ q ∈ squarefreeCorrelationModuli N, maxReducedProgressionError P Y q) ≤
        (Y:ℝ) / (2*L)^(2*(m+2)+3+⌈((2:ℝ)^m)^2⌉₊) →
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor m h p
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y
      |divisorCorrelation P (boundedCorrelationTuples m N) h f / Y - main.re| ≤
        (M*Real.sqrt Cd + C*(Real.log L)^n) * (‖scale‖ / Real.sqrt L) := by
  obtain ⟨W,C,Cpoint,Cd,n,hC,hCp,hCd,hcorr⟩ :=
    simplex_prime_correlation_of_reduced_max_saving F hcompact hsmooth σ hSimplex
  refine ⟨W,C,Cpoint,Cd,n,hC,hCp,hCd,?_⟩
  filter_upwards [hcorr,eventually_ge_atTop (1:ℝ),eventually_ge_atTop Cpoint] with L hc hL hCpL
  intro h D N X Y P f M hD hDexp hshift hDbound hN hM hF hFbound
    hN2 hNX hNY hlog hlogL htop hP hsum
  have hh := hc h D N X Y P f M (2*L) (m+2) hD hDexp hshift hDbound hN hM hF hFbound
    hN2 hNX hNY hlog (by linarith) (by linarith) hlogL htop hP hsum
  have ht := inverse_power_tail_le_shift_scale h L hL
  have hpow : L^(m+2) ≤ (2*L)^(m+2) := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hinv : 1/(2*L)^(m+2) ≤ 1/L^(m+2) :=
    one_div_le_one_div_of_le (by positivity) hpow
  have ht' := hinv.trans ht
  have hs := mul_le_mul_of_nonneg_left ht'  (mul_nonneg hM (Real.sqrt_nonneg Cd))
  apply hh.trans
  calc
    M * (Real.sqrt Cd / (2*L)^(m+2)) + C * (Real.log L)^n *
      (‖(L:ℂ)^(-((shiftValues h).card:ℤ))‖ / Real.sqrt L) ≤
      M*Real.sqrt Cd * (‖(L:ℂ)^(-((shiftValues h).card:ℤ))‖ / Real.sqrt L) +
      C * (Real.log L)^n * (‖(L:ℂ)^(-((shiftValues h).card:ℤ))‖ / Real.sqrt L) := by
        have hs' : M * (Real.sqrt Cd / (2*L)^(m+2)) ≤
            M*Real.sqrt Cd * (‖(L:ℂ)^(-((shiftValues h).card:ℤ))‖ / Real.sqrt L) := by
          convert hs using 1 <;> ring
        linarith
    _ = _ := by ring

#print axioms simplex_prime_correlation_max_at_paper_scale
end PrimeShifts
