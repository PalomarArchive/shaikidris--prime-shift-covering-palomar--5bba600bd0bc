module
public import ProgressionRealMax
public import CorrelationPrimeTransfer
public import CorrelationScale
public import PrimeShifts.Definitions
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- Uniform paper-scale correlation on actual real-start blocks. The sole
analytic input is the displayed maximal progression-error saving. -/
theorem real_block_correlation_at_paper_scale {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (σ : ℝ)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∃ C Cpoint Cd : ℝ, ∃ n : ℕ,
      0 ≤ C ∧ 0 ≤ Cpoint ∧ 0 ≤ Cd ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ) (N : ℕ) (X Y : ℝ)
      (f : (Fin m → ℕ) → ℝ) (M : ℝ),
      1 ≤ D → (D:ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp (σ*L) ≤ N → 0 ≤ M →
      (∀ d, (f d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L))) →
      (∀ d ∈ boundedCorrelationTuples m N, |f d| ≤ M) →
      0 ≤ X → 1 ≤ Y → 2 ≤ N → (N:ℝ) < X → (N:ℝ) ≤ Y → 1 ≤ Real.log N →
      Real.log N ≤ 2*L → Real.log (((⌊X⌋₊ + ⌈Y⌉₊ + 1:ℕ):ℝ)) ≤ 2*L →
      (∑ q ∈ squarefreeCorrelationModuli N, maxReducedProgressionError (primesInBlock X Y) Y q) ≤
        Y / (2*L)^(2*(m+2)+3+⌈((2:ℝ)^m)^2⌉₊) →
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor m h p
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y
      |divisorCorrelation (primesInBlock X Y) (boundedCorrelationTuples m N) h f / Y - main.re| ≤
        (M*Real.sqrt Cd + C*(Real.log L)^n) * (‖scale‖ / Real.sqrt L) := by
  obtain ⟨W,C,n,hC,hcorr⟩ := simplex_prime_correlation_of_progression_errors F hcompact hsmooth σ hSimplex
  obtain ⟨Cpoint,Cd,hCp,hCd,hsave⟩ := real_max_progression_error_weighted_saving m
  refine ⟨W,C,Cpoint,Cd,n,hC,hCp,hCd,?_⟩
  filter_upwards [hcorr,eventually_ge_atTop (1:ℝ),eventually_ge_atTop Cpoint] with L hc hL hCpL
  intro h D N X Y f M hD hDX hshift hDbound hN hM hF hFbound hX hY hN2 hNX hNY hlog hlogN htop hsum
  have hYpos : 0 < Y := by linarith
  have hprime : ∀ p ∈ primesInBlock X Y, p.Prime ∧ X ≤ p ∧ (p:ℝ) ≤ X+Y := by
    intro p hp
    simp only [primesInBlock, Finset.mem_filter, Finset.mem_Ioc] at hp
    have hpLower : ((⌊X⌋₊+1:ℕ):ℝ) ≤ p := by exact_mod_cast hp.1.1
    have hpUpper : (p:ℝ) ≤ (⌊X+Y⌋₊:ℝ) := by exact_mod_cast hp.1.2
    have hf := Nat.floor_le (show 0 ≤ X+Y by linarith)
    have hc' := Nat.lt_floor_add_one X
    refine ⟨hp.2,?_,?_⟩ <;> push_cast at * <;> linarith
  have hprimeN : ∀ p ∈ primesInBlock X Y, p.Prime ∧ N < p := by
    intro p hp
    obtain ⟨hp,hlo,_⟩ := hprime p hp
    refine ⟨hp,?_⟩
    exact_mod_cast lt_of_lt_of_le hNX hlo
  have hAP : ∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
      |logPrimeResidue (primesInBlock X Y) q a - Y / q.totient| ≤
        maxReducedProgressionError (primesInBlock X Y) Y q := by
    intro q hq a ha hac
    exact reduced_progression_error_le_max _ _ q a ha hac
  have hh := hc h D N (primesInBlock X Y) f Y M (maxReducedProgressionError (primesInBlock X Y) Y)
    hD hDX hshift hDbound hN hYpos hM hF hFbound
    (maxReducedProgressionError_nonneg _ _) hprimeN hAP
  have hs := hsave X Y N (primesInBlock X Y) (2*L) (m+2) hX hY hN2 hlog
    (by linarith) (by linarith) hlogN htop hNY hprime hsum
  have ht := inverse_power_tail_le_shift_scale h L hL
  have hpow : L^(m+2) ≤ (2*L)^(m+2) := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hinv : 1/(2*L)^(m+2) ≤ 1/L^(m+2) := one_div_le_one_div_of_le (by positivity) hpow
  have hs' := mul_le_mul_of_nonneg_left (hinv.trans ht) (mul_nonneg hM (Real.sqrt_nonneg Cd))
  have hw := mul_le_mul_of_nonneg_left hs hM
  apply hh.trans
  have heq : M * (∑ q ∈ squarefreeCorrelationModuli N,
      (((2^m)^q.primeFactors.card : ℕ):ℝ) * maxReducedProgressionError (primesInBlock X Y) Y q) / Y =
      M * ((∑ q ∈ squarefreeCorrelationModuli N,
      (((2^m)^q.primeFactors.card : ℕ):ℝ) * maxReducedProgressionError (primesInBlock X Y) Y q) / Y) := by ring
  rw [heq]
  have hsmall : M*(Real.sqrt Cd/(2*L)^(m+2)) ≤
      M*Real.sqrt Cd * (‖(L:ℂ)^(-((shiftValues h).card:ℤ))‖/Real.sqrt L) := by
    convert hs' using 1 <;> ring
  have hsum' : M*((∑ q ∈ squarefreeCorrelationModuli N,
      (((2^m)^q.primeFactors.card : ℕ):ℝ) * maxReducedProgressionError (primesInBlock X Y) Y q) / Y) ≤
      M*Real.sqrt Cd * (‖(L:ℂ)^(-((shiftValues h).card:ℤ))‖/Real.sqrt L) := hw.trans hsmall
  calc
    _ ≤ M*Real.sqrt Cd * (‖(L:ℂ)^(-((shiftValues h).card:ℤ))‖/Real.sqrt L) +
      C*(Real.log L)^n*(‖(L:ℂ)^(-((shiftValues h).card:ℤ))‖/Real.sqrt L) := by linarith
    _ = _ := by ring

#print axioms real_block_correlation_at_paper_scale
end PrimeShifts
