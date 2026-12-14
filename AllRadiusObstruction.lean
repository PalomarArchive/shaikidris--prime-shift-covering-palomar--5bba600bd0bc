module
public import LargeRadiusRealRounding
public import SmallRadiusManuscriptRealInput
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- A full-block saving over the usual exponential cutoff includes the
modulus-one saving needed for the half-to-full mass comparison. -/
theorem full_modulus_one_saving_of_cutoff (σ θ : ℝ)
    (hFull : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ*L)⌉₊),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) / Real.exp (θ*L)) * L^0) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli 1,
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) / Real.exp (θ*L)) * L^0) atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ hFull
  · filter_upwards [] with L
    apply mul_nonneg
    · apply div_nonneg ?_ (Real.exp_pos _).le
      exact Finset.sum_nonneg (fun q hq => max_mangoldt_block_error_nonneg _ _ _)
    · positivity
  · filter_upwards [] with L
    have hN : 1 ≤ ⌈Real.exp (σ*L)⌉₊ := Nat.one_le_ceil_iff.mpr (Real.exp_pos _)
    have hsub : squarefreeCorrelationModuli 1 ⊆ squarefreeCorrelationModuli (⌈Real.exp (σ*L)⌉₊) := by
      intro q hq
      obtain ⟨hi,hsf⟩ := Finset.mem_filter.mp hq
      obtain ⟨h1,hq⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1,hq.trans hN⟩,hsf⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q =>
      maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) hsub
      (fun q hq hn => max_mangoldt_block_error_nonneg _ _ _)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum (Real.exp_pos _).le) (by positivity)

/-- Clipping a radius at L² preserves divergence of the radius-to-log
ratio, even when the original radius moves between the two regimes. -/
theorem clipped_radius_ratio_tendsto (d : ℝ → ℝ)
    (hd : Tendsto (fun L : ℝ => d L/L) atTop atTop) :
    Tendsto (fun L : ℝ => min (d L) (L^2)/L) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [hd.eventually_ge_atTop B,eventually_ge_atTop (max B 1)] with L hratio hL
  have hLpos : 0 < L := by have := le_max_right B (1:ℝ); linarith
  have hLB : B ≤ L := (le_max_left _ _).trans hL
  by_cases h : d L ≤ L^2
  · rw [min_eq_left h]
    exact hratio
  · rw [min_eq_right (le_of_not_ge h)]
    have heq : L^2/L = L := by field_simp
    rw [heq]
    exact hLB

/-- Uniform obstruction across both radius regimes, even when the radius
oscillates around L², conditional on the stated full- and half-block savings. -/
theorem all_radius_uniform_obstruction_of_savings
    (ρ σ σ' σ₁ θ τ C : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσσ₁ : σ' < σ₁) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ₁+1/2 < τ) (hθ : θ ≤ 1)
    (hC : 0 ≤ C) (d : ℝ → ℝ)
    (hd : Tendsto (fun L : ℝ => d L/L) atTop atTop)
    (hcap : ∀ᶠ L : ℝ in atTop, d L ≤ Real.exp L)
    (hFull : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
          Real.exp (θ*L)) * L^T) atTop (𝓝 0))
    (hHalf : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      AdmissibleShifts (d L) H →
      (H.card:ℝ) * Real.log (Real.log (d L/L)) / L ≤ C →
      δ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \ coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
        (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  let ds : ℝ → ℝ := fun L => min (d L) (L^2)
  let dl : ℝ → ℝ := fun L => max (d L) (L^2)
  have hsdiv : Tendsto (fun L : ℝ => ds L/L) atTop atTop := clipped_radius_ratio_tendsto d hd
  have hsupper : ∀ᶠ L : ℝ in atTop, ds L ≤ L^2 := by
    filter_upwards [] with L
    exact min_le_right _ _
  have hlbounds : ∀ᶠ L : ℝ in atTop, L^2 ≤ dl L ∧ dl L ≤ Real.exp L := by
    filter_upwards [hcap,(Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop 1,
      eventually_ge_atTop (1:ℝ)] with L hc he hL
    have hLpos : 0 < L := by linarith
    have hle : L^2 ≤ Real.exp L := by simpa using (le_div_iff₀ (sq_pos_of_pos hLpos)).mp he
    exact ⟨le_max_right _ _, max_le hc hle⟩
  obtain ⟨δs,hδs,hsmall⟩ := manuscript_rounded_divergent_real_radius_uniform_obstruction_le_one_from_saving_real_input
    ρ σ σ' σ₁ θ τ C hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ hC ds hsdiv hsupper hFull
  have hσθ : σ < θ := by linarith
  obtain ⟨δl,hδl,hlarge⟩ := full_block_large_real_radius_obstruction ρ σ θ τ C hρ hgap hθ hτ hτθ
    (by linarith) hC dl hlbounds hHalf (full_modulus_one_saving_of_cutoff σ' θ (hFull 0))
  refine ⟨min δs δl,lt_min hδs hδl,?_⟩
  filter_upwards [hsmall,hlarge,hd.eventually_ge_atTop (Real.exp (Real.exp 1)),
    eventually_ge_atTop (1:ℝ)] with L hs hl hratio hL H hH hb
  have hLpos : 0 < L := by linarith
  have hlog : Real.exp 1 ≤ Real.log (d L/L) := by
    have hh := Real.log_le_log (Real.exp_pos _) hratio
    simpa only [Real.log_exp] using hh
  have hg : 0 < Real.log (Real.log (d L/L)) := by
    have hh := Real.log_le_log (Real.exp_pos _) hlog
    have h1 : (0:ℝ) < 1 := by norm_num
    exact h1.trans_le (by simpa only [Real.log_exp] using hh)
  by_cases h : d L ≤ L^2
  · have he : ds L = d L := min_eq_left h
    have hh : AdmissibleShifts (ds L) H := by simpa only [he] using hH
    have hb' : (H.card:ℝ) * Real.log (Real.log (ds L/L)) / L ≤ C := by simpa only [he] using hb
    exact (min_le_left δs δl).trans (hs H hh hb')
  · have he : dl L = d L := max_eq_left (le_of_not_ge h)
    have hh : AdmissibleShifts (dl L) H := by simpa only [he] using hH
    have hb' : (H.card:ℝ) ≤ C*L / Real.log (Real.log (dl L/L)) := by
      rw [he]
      apply (le_div_iff₀ hg).2
      have ht := (div_le_iff₀ hLpos).mp hb
      nlinarith
    exact (min_le_right δs δl).trans (hl H hh hb')

/-- A bounded radius leaves a positive missed fraction even if it is
bounded only on a subsequence of scales. -/
theorem bounded_radius_uniform_obstruction_of_savings
    (ρ σ σ' σ₁ θ τ B : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσσ₁ : σ' < σ₁) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ₁+1/2 < τ) (hθ : θ ≤ 1)
    (hB : 0 < B) (d : ℝ → ℝ) (hd : ∀ᶠ L : ℝ in atTop, 1 ≤ d L)
    (hFull : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
          Real.exp (θ*L)) * L^T) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, d L/L ≤ B → ∀ H : Finset ℤ,
      AdmissibleShifts (d L) H →
      δ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \ coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
        (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  let ds : ℝ → ℝ := fun L => min (d L) (B*L)
  have hsmall : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ ds L ∧ ds L ≤ L^2 ∧ ds L ≤ B*L := by
    filter_upwards [hd,eventually_ge_atTop (max (1/B) (max B 1))] with L hdL hL
    have hLB : B ≤ L := (le_max_left B (1:ℝ)).trans ((le_max_right _ _).trans hL)
    have hL1 : 1 ≤ L := (le_max_right B (1:ℝ)).trans ((le_max_right _ _).trans hL)
    have hLdiv : 1/B ≤ L := (le_max_left _ _).trans hL
    have hBL : 1 ≤ B*L := by
      have hh := (div_le_iff₀ hB).mp hLdiv
      nlinarith
    have hBLsq : B*L ≤ L^2 := by nlinarith
    exact ⟨by linarith,le_min hdL hBL,(min_le_right _ _).trans hBLsq,min_le_right _ _⟩
  obtain ⟨δ,hδ,hbound⟩ := manuscript_rounded_bounded_real_radius_uniform_obstruction_le_one_from_saving_real_input
    ρ σ σ' σ₁ θ τ B hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ hB.le ds hsmall hFull
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with L hb hL hratio H hH
  have hle : d L ≤ B*L := (div_le_iff₀ hL).mp hratio
  have he : ds L = d L := min_eq_left hle
  apply hb H
  simpa only [he] using hH

/-- Both manuscript obstruction fields follow from the full- and half-block
savings, with all quantifiers transferred from L to the original X scale. -/
theorem density_one_obstructions_of_distribution_savings
    (ρ σ σ' σ₁ θ τ : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσσ₁ : σ' < σ₁) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ₁+1/2 < τ) (hθ : θ ≤ 1)
    (D : ℝ → ℝ) (hD : ∀ᶠ x : ℝ in atTop, 1 ≤ D x)
    (hcap : ∀ᶠ x : ℝ in atTop, D x ≤ x)
    (hFull : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
          Real.exp (θ*L)) * L^T) atTop (𝓝 0))
    (hHalf : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0)) :
    DensityOneObstructions θ D := by
  let d : ℝ → ℝ := fun L => D (Real.exp L)
  have hd : ∀ᶠ L : ℝ in atTop, 1 ≤ d L := Real.tendsto_exp_atTop.eventually hD
  have hc : ∀ᶠ L : ℝ in atTop, d L ≤ Real.exp L := Real.tendsto_exp_atTop.eventually hcap
  constructor
  · intro B hB
    obtain ⟨δ,hδ,hbound⟩ := bounded_radius_uniform_obstruction_of_savings
      ρ σ σ' σ₁ θ τ B hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ hB d hd hFull
    refine ⟨δ,hδ,?_⟩
    have he := Real.tendsto_log_atTop.eventually hbound
    filter_upwards [he,eventually_gt_atTop (1:ℝ)] with x hx hxpos hratio H hH
    have hxp : 0 < x := by linarith
    have heq : Real.exp (Real.log x) = x := Real.exp_log hxp
    have hpow : Real.exp (θ*Real.log x) = x^θ := by
      rw [Real.rpow_def_of_pos hxp]
      congr 1
      ring
    simp only [d,heq,hpow] at hx
    exact hx hratio H hH
  · intro hdiv B hB
    have hddiv : Tendsto (fun L : ℝ => d L/L) atTop atTop := by
      have hh := hdiv.comp Real.tendsto_exp_atTop
      simpa only [Function.comp_def,Real.log_exp,d] using hh
    obtain ⟨δ,hδ,hbound⟩ := all_radius_uniform_obstruction_of_savings
      ρ σ σ' σ₁ θ τ B hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ hB.le d hddiv hc hFull hHalf
    refine ⟨δ,hδ,?_⟩
    have he := Real.tendsto_log_atTop.eventually hbound
    filter_upwards [he,eventually_gt_atTop (1:ℝ)] with x hx hxpos H hH hbudget
    have hxp : 0 < x := by linarith
    have heq : Real.exp (Real.log x) = x := Real.exp_log hxp
    have hpow : Real.exp (θ*Real.log x) = x^θ := by
      rw [Real.rpow_def_of_pos hxp]
      congr 1
      ring
    simp only [d,heq,hpow] at hx
    exact hx H hH hbudget

theorem density_one_iff_of_distribution_savings
    (ρ σ σ' σ₁ θ τ : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσσ₁ : σ' < σ₁) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ₁+1/2 < τ) (hθ : θ ≤ 1)
    (D B : ℝ → ℝ) (hs : ShortIntervalPrimeSupply θ) (hD : ∀ᶠ x : ℝ in atTop, 1 ≤ D x)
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
  have hθpos : 0 < θ := by linarith
  have hob := density_one_obstructions_of_distribution_savings ρ σ σ' σ₁ θ τ
    hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ D hD hcap hFull hHalf
  exact densityOneCover_iff_of_obstructions θ hθpos hθ hs D B hcap hob

#print axioms density_one_iff_of_distribution_savings
#print axioms density_one_obstructions_of_distribution_savings
#print axioms bounded_radius_uniform_obstruction_of_savings
#print axioms all_radius_uniform_obstruction_of_savings
#print axioms full_modulus_one_saving_of_cutoff
#print axioms clipped_radius_ratio_tendsto
end PrimeShifts
