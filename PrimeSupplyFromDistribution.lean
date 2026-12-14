module
public import AllRadiusObstruction
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Modulus-one full-block von Mangoldt saving implies the prime-supply
lower bound needed by the constructive direction. -/
theorem short_interval_prime_supply_of_modulus_one_saving
    (θ : ℝ) (hθ : θ ≤ 1) (hθhalf : 1/2 < θ)
    (hFull : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli 1,
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) / Real.exp (θ*L)) * L^0) atTop (𝓝 0)) :
    ShortIntervalPrimeSupply θ := by
  have hcut : ∀ᶠ L : ℝ in atTop, ((1:ℕ):ℝ) ≤ Real.exp (0*L) := by simp
  have hsave := prime_progression_saving_of_mangoldt_saving 0 θ hθ (by linarith) 0 (fun _ => 1) hcut hFull
  have hmass := modulus_one_prime_mass_from_saving
    (fun L => primesInBlock (Real.exp L) (Real.exp (θ*L))) (fun L => Real.exp (θ*L)) (fun _ => 1)
    (by filter_upwards [] with L; exact Real.exp_pos _) (by simp)
    (by simpa only [pow_zero,mul_one] using hsave)
  have hevent := (Metric.tendsto_nhds.mp hmass) (1/2) (by norm_num)
  have hcount : ∀ᶠ L : ℝ in atTop,
      (1/4:ℝ)*(Real.exp (θ*L)/L) ≤ ((primesInBlock (Real.exp L) (Real.exp (θ*L))).card:ℝ) := by
    filter_upwards [hevent,eventually_ge_atTop (1:ℝ)] with L he hL
    let P := primesInBlock (Real.exp L) (Real.exp (θ*L))
    let Y := Real.exp (θ*L)
    have hLpos : 0 < L := by linarith
    have hYpos : 0 < Y := Real.exp_pos _
    have herr : |(logPrimeResidue P 1 0-Y)/Y| < 1/2 := by
      simpa [P,Y,Real.dist_eq,abs_div,abs_of_pos hYpos] using he
    have herr' := (abs_lt.mp herr).1
    have hlt := (lt_div_iff₀ hYpos).mp herr'
    have heq : logPrimeResidue P 1 0 = ∑ n ∈ P, Real.log n := by simp [logPrimeResidue,Nat.mod_one]
    rw [heq] at hlt
    have hX : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    have hYX : Y ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith)
    have hupper : (∑ n ∈ P, Real.log n) ≤ (P.card:ℝ)*(2*L) := by
      calc
        _ ≤ ∑ _n ∈ P, 2*L := by
          apply Finset.sum_le_sum
          intro n hn
          have hh := (prime_block_log_bounds (Real.exp L) Y hX hYpos.le hYX n hn).2
          simpa only [Real.log_exp] using hh
        _ = _ := by simp
    change (1/4:ℝ)*(Y/L) ≤ (P.card:ℝ)
    have hh : Y ≤ 4*(P.card:ℝ)*L := by nlinarith
    have hdiv : Y/L ≤ 4*(P.card:ℝ) := (div_le_iff₀ hLpos).2 hh
    nlinarith
  refine ⟨1/4,by norm_num,?_⟩
  have he := Real.tendsto_log_atTop.eventually hcount
  filter_upwards [he,eventually_gt_atTop (1:ℝ)] with x hx hx1
  have hxpos : 0 < x := by linarith
  have heq := Real.exp_log hxpos
  have hp : Real.exp (θ*Real.log x) = x^θ := by
    rw [Real.rpow_def_of_pos hxpos]
    congr 1
    ring
  simpa only [heq,hp] using hx

theorem density_one_iff_of_distribution_savings_no_supply
    (ρ σ σ' σ₁ θ τ : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσσ₁ : σ' < σ₁) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ₁+1/2 < τ) (hθ : θ ≤ 1)
    (D B : ℝ → ℝ) (hD : ∀ᶠ x : ℝ in atTop, 1 ≤ D x)
    (hcap : ∀ᶠ x : ℝ in atTop, D x ≤ x)
    (hFull : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
          Real.exp (θ*L)) * L^T) atTop (𝓝 0))
    (hHalf : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0)) :
    (∃ H : ℝ → Finset ℤ,
      (∀ᶠ x : ℝ in atTop, AdmissibleShifts (D x) (H x) ∧ ((H x).card : ℝ) ≤ B x) ∧
      Tendsto (fun x : ℝ => inBlockMissFraction x (x ^ θ) (H x)) atTop (𝓝 0)) ↔
    Tendsto (fun x : ℝ => D x / Real.log x) atTop atTop ∧
      Tendsto (fun x : ℝ => B x * Real.log (Real.log (D x / Real.log x)) / Real.log x) atTop atTop := by
  have hθhalf : (1/2:ℝ) < θ := by linarith
  have hs := short_interval_prime_supply_of_modulus_one_saving θ hθ hθhalf
    (full_modulus_one_saving_of_cutoff σ' θ (hFull 0))
  exact density_one_iff_of_distribution_savings ρ σ σ' σ₁ θ τ
    hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ D B hs hD hcap hFull hHalf

#print axioms density_one_iff_of_distribution_savings_no_supply
#print axioms short_interval_prime_supply_of_modulus_one_saving
end PrimeShifts
