module
public import CorrelationPaperFromMangoldt
public import SmallRadiusRoundedGeometryEndpoint
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- The paper's rounded divisor cutoff and block length satisfy the strict
exponent-margin geometry for every θ ≤ 1. -/
theorem rounded_full_correlation_geometry
    (σ ρ θ τ : ℝ) (hσ : 0 < σ) (hσρ : σ < ρ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1) :
    ∀ᶠ L : ℝ in atTop,
      ((⌈Real.exp (σ*L)⌉₊:ℕ):ℝ) ≤ Real.exp (ρ*L) ∧
      1 ≤ Real.exp L + ((⌊Real.exp (θ*L)⌋₊:ℕ):ℝ) ∧
      Real.exp L + ((⌊Real.exp (θ*L)⌋₊:ℕ):ℝ) ≤ 2*Real.exp L ∧
      Real.exp (τ*L) ≤ ((⌊Real.exp (θ*L)⌋₊:ℕ):ℝ) := by
  filter_upwards [rounded_full_block_transfer_geometry_le_one σ ρ θ τ hσ hσρ hτ hτθ hθ,
    eventually_ge_atTop (1:ℝ)] with L hg hL
  have hθL : θ*L ≤ L := by nlinarith
  have hY : ((⌊Real.exp (θ*L)⌋₊:ℕ):ℝ) ≤ Real.exp L :=
    (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr hθL)
  have hX : (1:ℝ) ≤ Real.exp L := by
    simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ L by linarith)
  refine ⟨hg.1,?_,?_,hg.2.2.2⟩
  · have hy0 : (0:ℝ) ≤ ((⌊Real.exp (θ*L)⌋₊:ℕ):ℝ) := by positivity
    linarith
  · linarith

noncomputable def paperCorrelationCutoff (σ L : ℝ) : ℕ := ⌈Real.exp (σ*L)⌉₊
noncomputable def paperCorrelationLength (θ L : ℝ) : ℕ := ⌊Real.exp (θ*L)⌋₊

/-- The paper's rounded cutoff and length supply the correlation geometry;
the external Mangoldt saving remains explicit. -/
theorem rounded_full_block_correlation_of_mangoldt {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (σ ρ θ τ : ℝ) (hσ : 0 < σ) (hσρ : σ < ρ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1) (hmargin : ρ+1/2 < τ)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0)
    (hMangoldt : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ L),
        maxMangoldtBlockError (Real.exp L) (paperCorrelationLength θ L:ℝ) q) /
          (paperCorrelationLength θ L:ℝ)) *
        L^(2*(m+2)+3+⌈((2:ℝ)^m)^2⌉₊)) atTop (𝓝 0)) :
    let N := paperCorrelationCutoff σ
    let Y := paperCorrelationLength θ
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
  exact simplex_prime_block_correlation_of_mangoldt_saving F hcompact hsmooth σ ρ τ hmargin hSimplex
    (paperCorrelationCutoff σ) (paperCorrelationLength θ)
    (by simpa only [paperCorrelationCutoff,paperCorrelationLength] using
      rounded_full_correlation_geometry σ ρ θ τ hσ hσρ hτ hτθ hθ) hMangoldt

/-- The paper's cutoff and length have the order required by the
integer-block correlation on every sufficiently large integer start. -/
theorem rounded_correlation_integer_order
    (σ ρ θ τ : ℝ) (hσ : 0 < σ) (hσρ : σ < ρ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1) (hmargin : ρ+1/2 < τ) :
    ∀ᶠ X : ℕ in atTop,
      let L := Real.log (X:ℝ)
      let N := paperCorrelationCutoff σ L
      let Y := paperCorrelationLength θ L
      2 ≤ N ∧ N < X ∧ N ≤ Y ∧ Y ≤ X ∧ 1 ≤ Real.log N := by
  have hlim : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hσlim : Tendsto (fun X : ℕ => σ * Real.log (X:ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hσ).mpr hlim
  filter_upwards [hlim.eventually (rounded_full_correlation_geometry σ ρ θ τ hσ hσρ hτ hτθ hθ),
    hσlim.eventually_ge_atTop 1, eventually_ge_atTop (2:ℕ)] with X hg hs hX
  let L : ℝ := Real.log (X:ℝ)
  let N : ℕ := paperCorrelationCutoff σ L
  let Y : ℕ := paperCorrelationLength θ L
  have hXpos : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hcut : Real.exp (σ*L) ≤ (N:ℝ) := Nat.le_ceil _
  have hYupper : (Y:ℝ) ≤ X := by
    calc
      _ ≤ Real.exp (θ*L) := Nat.floor_le (Real.exp_pos _).le
      _ ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith)
      _ = X := Real.exp_log hXpos
  have hYnat : Y ≤ X := by exact_mod_cast hYupper
  have hρτ : ρ < τ := by linarith
  have hNltYreal : (N:ℝ) < Y := by
    have hNup : (N:ℝ) ≤ Real.exp (ρ*L) := hg.1
    have hYlo : Real.exp (τ*L) ≤ (Y:ℝ) := hg.2.2.2
    exact lt_of_le_of_lt hNup ((Real.exp_lt_exp.mpr (by nlinarith)).trans_le hYlo)
  have hNltY : N < Y := by exact_mod_cast hNltYreal
  have hNltX : N < X := hNltY.trans_le hYnat
  have hexp2 : (2:ℝ) ≤ Real.exp (σ*L) := by
    have h := Real.add_one_le_exp (σ*L)
    nlinarith
  have hN2 : 2 ≤ N := by exact_mod_cast hexp2.trans hcut
  have hlog : 1 ≤ Real.log N := by
    have h := Real.log_le_log (Real.exp_pos (σ*L)) hcut
    rw [Real.log_exp] at h
    linarith
  exact ⟨hN2,hNltX,hNltY.le,hYnat,hlog⟩

/-- On sufficiently large integer starts, the rounded cutoff and length
satisfy all geometric hypotheses of the paper-scale correlation bound. -/
theorem rounded_full_block_correlation_with_geometry {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (σ ρ θ τ : ℝ) (hσ : 0 < σ) (hσρ : σ < ρ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1) (hmargin : ρ+1/2 < τ)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0)
    (hMangoldt : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ L),
        maxMangoldtBlockError (Real.exp L) (paperCorrelationLength θ L:ℝ) q) /
          (paperCorrelationLength θ L:ℝ)) *
        L^(2*(m+2)+3+⌈((2:ℝ)^m)^2⌉₊)) atTop (𝓝 0)) :
    let N := paperCorrelationCutoff σ
    let Y := paperCorrelationLength θ
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∃ C Cpoint Cd : ℝ, ∃ n : ℕ,
      0 ≤ C ∧ 0 ≤ Cpoint ∧ 0 ≤ Cd ∧
      ∀ᶠ X : ℕ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ)
      (f : (Fin m → ℕ) → ℝ) (M : ℝ),
      1 ≤ D → D ≤ X → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      0 ≤ M →
      (∀ d, (f d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/Real.log X))) →
      (∀ d ∈ boundedCorrelationTuples m (N (Real.log X)), |f d| ≤ M) →
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor m h p
      let scale : ℂ := (Real.log X:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y
      |divisorCorrelation (primesInBlock X (Y (Real.log X)))
        (boundedCorrelationTuples m (N (Real.log X))) h f / (Y (Real.log X):ℝ) - main.re| ≤
        (M*Real.sqrt Cd + C*(Real.log (Real.log X))^n) * (‖scale‖ / Real.sqrt (Real.log X)) := by
  obtain ⟨W,C,Cpoint,Cd,n,hC,hCp,hCd,hcorr⟩ :=
    rounded_full_block_correlation_of_mangoldt F hcompact hsmooth σ ρ θ τ
      hσ hσρ hτ hτθ hθ hmargin hSimplex hMangoldt
  refine ⟨W,C,Cpoint,Cd,n,hC,hCp,hCd,?_⟩
  filter_upwards [hcorr,rounded_correlation_integer_order σ ρ θ τ hσ hσρ hτ hτθ hθ hmargin]
    with X hc hg
  intro h D f M hD hDX hshift hDbound hM hF hFbound
  have hN : Real.exp (σ*Real.log X) ≤ (paperCorrelationCutoff σ (Real.log X):ℝ) := Nat.le_ceil _
  exact hc h D f M hD hDX hshift hDbound hN hM hF hFbound hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2

#print axioms rounded_full_block_correlation_with_geometry

#print axioms rounded_correlation_integer_order

#print axioms rounded_full_block_correlation_of_mangoldt

#print axioms rounded_full_correlation_geometry
end PrimeShifts
