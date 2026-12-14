module
public import ConditionedPaperCutoff
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- Membership in the real block gives the prime and endpoint properties
required by the progression-error envelope. -/
theorem prime_in_real_block_bounds (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (p : ℕ) (hp : p ∈ primesInBlock X Y) :
    p.Prime ∧ X ≤ p ∧ (p:ℝ) ≤ X+Y := by
  simp only [primesInBlock, Finset.mem_filter, Finset.mem_Ioc] at hp
  have hlo : ((⌊X⌋₊+1:ℕ):ℝ) ≤ p := by exact_mod_cast hp.1.1
  have hhi : (p:ℝ) ≤ (⌊X+Y⌋₊:ℝ) := by exact_mod_cast hp.1.2
  have hf := Nat.floor_le (show 0 ≤ X+Y by linarith)
  have hc := Nat.lt_floor_add_one X
  refine ⟨hp.2,?_,?_⟩ <;> push_cast at * <;> linarith

/-- Uniform conditioned relative correlation on both exact real blocks,
assuming the two displayed global Mangoldt savings. -/
theorem conditioned_paper_blocks_of_mangoldt {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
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
    ∃ A : 𝓢((Fin m → ℝ), ℂ), ∃ C Cd : ℝ, 0 ≤ C ∧ 0 ≤ Cd ∧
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
  obtain ⟨A,C,Cd,hC,hCd,hcorr⟩ := conditioned_real_correlation_relative_o F hcompact hsmooth σ hSimplex
  refine ⟨A,C,Cd,hC,hCd,?_⟩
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

#print axioms conditioned_paper_blocks_of_mangoldt
#print axioms prime_in_real_block_bounds
end PrimeShifts
