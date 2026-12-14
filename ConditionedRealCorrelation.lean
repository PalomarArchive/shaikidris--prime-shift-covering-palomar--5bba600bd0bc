module
public import ConditionedRealWeighted
public import PrimorialCorrelation
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- Conditioned correlation with the qW error bounded by one global
unweighted real-interval saving. The global saving remains an input. -/
theorem conditioned_real_correlation_of_unweighted_saving {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (σ : ℝ)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0) :
    ∃ A : 𝓢((Fin m → ℝ), ℂ), ∃ C Cd : ℝ, 0 ≤ C ∧ 0 ≤ Cd ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (h : Fin m → ℤ) (D : ℤ) (N K : ℕ) (X Y : ℝ)
      (P : Finset ℕ) (f : (Fin m → ℕ) → ℝ) (M z : ℝ) (k b : ℕ),
      1 ≤ D → (D:ℝ) ≤ L^2 → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp (σ*L) ≤ N → 0 ≤ M →
      (∀ d, (f d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L))) →
      (∀ d ∈ boundedCorrelationTuples m N, |f d| ≤ M) →
      0 ≤ X → 1 ≤ Y → 2 ≤ K → 1 ≤ Real.log K → 1 ≤ z → C ≤ z →
      Real.log K ≤ z → Real.log (((⌊X⌋₊ + ⌈Y⌉₊ + 1:ℕ):ℝ)) ≤ z → (K:ℝ) ≤ Y →
      (N:ℝ) < X → (∀ p ∈ P, p.Prime ∧ X ≤ p ∧ (p:ℝ) ≤ X+Y) →
      let W := primorial (smallRadiusCutoff L)
      N*W ≤ K → b < W → b.Coprime W →
      (∑ q ∈ squarefreeCorrelationModuli K, maxReducedProgressionError P Y q) ≤
        Y / z^(2*k+3+⌈((2:ℝ)^m)^2⌉₊) →
      let T := (boundedCorrelationTuples m N).filter (fun d => ∀ i, (d i).Coprime W)
      let B : ℂ := ((W : ℂ) / (Nat.totient W : ℂ)) ^ (shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*B) * ∫ y, A y * repeatedCoordinateKernel h y
      |divisorCorrelation (P.filter (fun p => p % W = b)) T h f /
        (Y / (Nat.totient W : ℝ)) - main.re| ≤
        M * ((Nat.totient W:ℝ)*(Real.sqrt Cd / z^k)) + ‖scale*B‖ * ε := by
  obtain ⟨A,hcorr⟩ := simplex_conditioned_small_radius_correlation F hcompact hsmooth σ hSimplex
  obtain ⟨C,Cd,hC,hCd,hsave⟩ := conditioned_real_error_of_unweighted_saving m
  refine ⟨A,C,Cd,hC,hCd,?_⟩
  intro ε hε
  filter_upwards [hcorr ε hε] with L hc
  intro h D N K X Y P f M z k b hD hDL hshift hDbound hN hM hF hFbound
    hX hY hK hlog hz hCz hlogz htop hKY hNX hP W hNW hb hbc hsum
  have hYpos : 0 < Y := by linarith
  have hprime : ∀ p ∈ P, p.Prime ∧ N < p := by
    intro p hp
    obtain ⟨hp,hlo,_⟩ := hP p hp
    refine ⟨hp,?_⟩
    exact_mod_cast lt_of_lt_of_le hNX hlo
  have hh := hc h D N P f Y M b hD hDL hshift hDbound hN hYpos hM hF hFbound hprime hb hbc
  have hs := hsave X Y K N W P z k hX hY hK hlog hz hCz hlogz htop hKY
    (primorial_pos _) (squarefree_primorial _) hNW hP hsum
  have hs' := mul_le_mul_of_nonneg_left hs hM
  apply hh.trans
  have heq : M * (∑ q ∈ (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W),
      (((2^m)^q.primeFactors.card : ℕ):ℝ) * maxReducedProgressionError P Y (q*W)) /
        (Y/(Nat.totient W:ℝ)) =
      M * ((∑ q ∈ (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W),
      (((2^m)^q.primeFactors.card : ℕ):ℝ) * maxReducedProgressionError P Y (q*W)) /
        (Y/(Nat.totient W:ℝ))) := by ring
  rw [heq]
  linarith

#print axioms conditioned_real_correlation_of_unweighted_saving
end PrimeShifts
