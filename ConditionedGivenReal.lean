module
public import ConditionedActualDiagonalMoment
public import PrimorialGivenWeight
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

theorem conditioned_real_correlation_of_unweighted_saving_given {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (A : 𝓢((Fin m → ℝ), ℂ)) (hrep : CorrelationDampedRep F A)
    (_hcompact : HasCompactSupport F) (_hsmooth : ContDiff ℝ ∞ F)
    (σ : ℝ)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0) :
    ∃ C Cd : ℝ, 0 ≤ C ∧ 0 ≤ Cd ∧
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
  have hcorr := simplex_conditioned_small_radius_correlation_given F A hrep σ hSimplex
  obtain ⟨C,Cd,hC,hCd,hsave⟩ := conditioned_real_error_of_unweighted_saving m
  refine ⟨C,Cd,hC,hCd,?_⟩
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



theorem conditioned_real_correlation_relative_budget_given {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (A : 𝓢((Fin m → ℝ), ℂ)) (hrep : CorrelationDampedRep F A)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (σ : ℝ)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0) :
    ∃ C Cd : ℝ, 0 ≤ C ∧ 0 ≤ Cd ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (h : Fin m → ℤ) (D : ℤ) (N K : ℕ) (X Y : ℝ)
      (P : Finset ℕ) (f : (Fin m → ℕ) → ℝ) (M : ℝ) (b : ℕ),
      1 ≤ D → (D:ℝ) ≤ L^2 → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp (σ*L) ≤ N → 0 ≤ M →
      (∀ d, (f d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L))) →
      (∀ d ∈ boundedCorrelationTuples m N, |f d| ≤ M) →
      0 ≤ X → 1 ≤ Y → 2 ≤ K → 1 ≤ Real.log K →
      Real.log K ≤ 2*L → Real.log (((⌊X⌋₊ + ⌈Y⌉₊ + 1:ℕ):ℝ)) ≤ 2*L → (K:ℝ) ≤ Y →
      (N:ℝ) < X → (∀ p ∈ P, p.Prime ∧ X ≤ p ∧ (p:ℝ) ≤ X+Y) →
      let W := primorial (smallRadiusCutoff L)
      N*W ≤ K → b < W → b.Coprime W →
      (∑ q ∈ squarefreeCorrelationModuli K, maxReducedProgressionError P Y q) ≤
        Y / (2*L)^(2*(m+5)+3+⌈((2:ℝ)^m)^2⌉₊) →
      let T := (boundedCorrelationTuples m N).filter (fun d => ∀ i, (d i).Coprime W)
      let B : ℂ := ((W : ℂ) / (Nat.totient W : ℂ)) ^ (shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*B) * ∫ y, A y * repeatedCoordinateKernel h y
      |divisorCorrelation (P.filter (fun p => p % W = b)) T h f /
        (Y / (Nat.totient W : ℝ)) - main.re| ≤
        ‖scale*B‖ * (ε + M*Real.sqrt Cd/Real.sqrt L) := by
  obtain ⟨C,Cd,hC,hCd,hcorr⟩ :=
    conditioned_real_correlation_of_unweighted_saving_given F A hrep hcompact hsmooth σ hSimplex
  refine ⟨C,Cd,hC,hCd,?_⟩
  intro ε hε
  filter_upwards [hcorr ε hε,eventually_ge_atTop (1:ℝ),eventually_ge_atTop C] with L hc hL hCL
  intro h D N K X Y P f M b hD hDL hshift hDbound hN hM hF hFbound
    hX hY hK hlog hlogz htop hKY hNX hP W hNW hb hbc hsum
  have hh := hc h D N K X Y P f M (2*L) (m+5) b hD hDL hshift hDbound hN hM hF hFbound
    hX hY hK hlog (by linarith) (by linarith) hlogz htop hKY hNX hP hNW hb hbc hsum
  have hrel := small_radius_totient_relative_budget h L hL
  have hmul := mul_le_mul_of_nonneg_left hrel (mul_nonneg hM (Real.sqrt_nonneg Cd))
  have hterm : M*((Nat.totient W:ℝ)*(Real.sqrt Cd/(2*L)^(m+5))) ≤
      ‖(L:ℂ)^(-((shiftValues h).card:ℤ)) *
        (((W:ℂ)/(Nat.totient W:ℂ))^(shiftValues h).card)‖ *
          (M*Real.sqrt Cd/Real.sqrt L) := by
    convert hmul using 1 <;> ring
  apply hh.trans
  linarith



theorem conditioned_real_correlation_relative_o_given {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (A : 𝓢((Fin m → ℝ), ℂ)) (hrep : CorrelationDampedRep F A)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (σ : ℝ)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0) :
    ∃ C Cd : ℝ, 0 ≤ C ∧ 0 ≤ Cd ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (h : Fin m → ℤ) (D : ℤ) (N K : ℕ) (X Y : ℝ)
      (P : Finset ℕ) (f : (Fin m → ℕ) → ℝ) (b : ℕ),
      1 ≤ D → (D:ℝ) ≤ L^2 → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp (σ*L) ≤ N →
      (∀ d, (f d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L))) →
      0 ≤ X → 1 ≤ Y → 2 ≤ K → 1 ≤ Real.log K →
      Real.log K ≤ 2*L → Real.log (((⌊X⌋₊ + ⌈Y⌉₊ + 1:ℕ):ℝ)) ≤ 2*L → (K:ℝ) ≤ Y →
      (N:ℝ) < X → (∀ p ∈ P, p.Prime ∧ X ≤ p ∧ (p:ℝ) ≤ X+Y) →
      let W := primorial (smallRadiusCutoff L)
      N*W ≤ K → b < W → b.Coprime W →
      (∑ q ∈ squarefreeCorrelationModuli K, maxReducedProgressionError P Y q) ≤
        Y / (2*L)^(2*(m+5)+3+⌈((2:ℝ)^m)^2⌉₊) →
      let T := (boundedCorrelationTuples m N).filter (fun d => ∀ i, (d i).Coprime W)
      let B : ℂ := ((W : ℂ) / (Nat.totient W : ℂ)) ^ (shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*B) * ∫ y, A y * repeatedCoordinateKernel h y
      |divisorCorrelation (P.filter (fun p => p % W = b)) T h f /
        (Y / (Nat.totient W : ℝ)) - main.re| ≤
        ‖scale*B‖ * ε := by
  obtain ⟨C,Cd,hC,hCd,hcorr⟩ :=
    conditioned_real_correlation_relative_budget_given F A hrep hcompact hsmooth σ hSimplex
  obtain ⟨B,hB⟩ := hsmooth.continuous.bounded_above_of_compact_support hcompact
  let B0 : ℝ := max B 0
  have hB0 : 0 ≤ B0 := le_max_right _ _
  refine ⟨C,Cd,hC,hCd,?_⟩
  intro ε hε
  have hhalf : 0 < ε/2 := by linarith
  have hlimit : Tendsto (fun L : ℝ => (B0*Real.sqrt Cd)/Real.sqrt L) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (B0*Real.sqrt Cd))
  have hsmall := hlimit.eventually (eventually_lt_nhds hhalf)
  filter_upwards [hcorr (ε/2) hhalf,hsmall] with L hc hs
  intro h D N K X Y P f b hD hDL hshift hDbound hN hF hX hY hK hlog hlogz htop hKY hNX hP W hNW hb hbc hsum
  have hFbound : ∀ d ∈ boundedCorrelationTuples m N, |f d| ≤ B0 := by
    intro d hd
    have hh := hB (WithLp.toLp 2 (fun i => Real.log (d i)/L))
    rw [← hF d, Complex.norm_real, Real.norm_eq_abs] at hh
    exact hh.trans (le_max_left _ _)
  have hh := hc h D N K X Y P f B0 b hD hDL hshift hDbound hN hB0 hF hFbound
    hX hY hK hlog hlogz htop hKY hNX hP hNW hb hbc hsum
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  linarith



end PrimeShifts
