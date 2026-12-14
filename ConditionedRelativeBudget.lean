module
public import ConditionedRealCorrelation
public import SmallRadiusBudget
public import PrimorialRatioBound
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- The full totient normalization is absorbed by three extra logarithmic
powers, uniformly in the shift pattern and without dividing by a singular
series. -/
theorem small_radius_totient_relative_budget {m : ℕ} (h : Fin m → ℤ) (L : ℝ)
    (hL : 1 ≤ L) :
    (Nat.totient (primorial (smallRadiusCutoff L)):ℝ) / (2*L)^(m+5) ≤
      ‖(L:ℂ)^(-((shiftValues h).card:ℤ)) *
        (((primorial (smallRadiusCutoff L):ℂ) /
          (Nat.totient (primorial (smallRadiusCutoff L)):ℂ)) ^ (shiftValues h).card)‖ / Real.sqrt L := by
  have hLpos : 0 < L := by linarith
  have hφ : (Nat.totient (primorial (smallRadiusCutoff L)):ℝ) ≤ L^3 := by
    have hh : (Nat.totient (primorial (smallRadiusCutoff L)):ℝ) ≤
        (primorial (smallRadiusCutoff L):ℝ) := by exact_mod_cast Nat.totient_le _
    exact hh.trans (small_radius_primorial_le_cube L hL)
  have hpow : L^(m+5) ≤ (2*L)^(m+5) := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hφ0 : 0 ≤ (Nat.totient (primorial (smallRadiusCutoff L)):ℝ) := by positivity
  have hfirst : (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)/(2*L)^(m+5) ≤
      L^3/L^(m+5) := by
    calc
      _ ≤ L^3/(2*L)^(m+5) := div_le_div_of_nonneg_right hφ (by positivity)
      _ ≤ L^3/L^(m+5) := div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  have hid : L^3/L^(m+5) = 1/L^(m+2) := by
    have he : m+5 = (m+2)+3 := by omega
    rw [he,pow_add]
    field_simp
  exact hfirst.trans (hid.le.trans (inverse_power_tail_le_primorial_scale h (smallRadiusCutoff L) L hL))

/-- Relative conditioned correlation with the totient loss absorbed. -/
theorem conditioned_real_correlation_relative_budget {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (σ : ℝ)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0) :
    ∃ A : 𝓢((Fin m → ℝ), ℂ), ∃ C Cd : ℝ, 0 ≤ C ∧ 0 ≤ Cd ∧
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
  obtain ⟨A,C,Cd,hC,hCd,hcorr⟩ :=
    conditioned_real_correlation_of_unweighted_saving F hcompact hsmooth σ hSimplex
  refine ⟨A,C,Cd,hC,hCd,?_⟩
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

/-- Relative little-o form with the test bound supplied by compactness. -/
theorem conditioned_real_correlation_relative_o {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (σ : ℝ)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0) :
    ∃ A : 𝓢((Fin m → ℝ), ℂ), ∃ C Cd : ℝ, 0 ≤ C ∧ 0 ≤ Cd ∧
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
  obtain ⟨A,C,Cd,hC,hCd,hcorr⟩ :=
    conditioned_real_correlation_relative_budget F hcompact hsmooth σ hSimplex
  obtain ⟨B,hB⟩ := hsmooth.continuous.bounded_above_of_compact_support hcompact
  let B0 : ℝ := max B 0
  have hB0 : 0 ≤ B0 := le_max_right _ _
  refine ⟨A,C,Cd,hC,hCd,?_⟩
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

#print axioms conditioned_real_correlation_relative_o

#print axioms conditioned_real_correlation_relative_budget

#print axioms small_radius_totient_relative_budget
end PrimeShifts
