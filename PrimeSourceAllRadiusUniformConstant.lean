module
public import PrimeSourceSmallUniformConstant
public import PrimeSourceLargeRealUniform

@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- One positive constant works for every divergent real radius function,
including functions oscillating across L². The short-interval source bound
is an explicit hypothesis. -/
theorem all_divergent_real_radii_uniform_constant_of_single_source
    (θ level : ℝ) (hlevel : 0 < level) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1)
    (hsource : ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ᶠ L : ℝ in atTop,
        let T : ℝ := ⌊2 * Real.exp L⌋₊
        (∑ q ∈ Finset.Icc 1 ⌊T^level / (Real.log T)^C⌋₊,
          sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
          K * (T^θ / (Real.log T)^k))
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℝ → ℝ),
      Tendsto (fun L : ℝ => d L/L) atTop atTop →
      (∀ᶠ L : ℝ in atTop, d L ≤ Real.exp L) →
      ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
        AdmissibleShifts (d L) H →
        (H.card:ℝ) * Real.log (Real.log (d L/L)) / L ≤ C →
        δ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \ coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
          (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  have hs := integer_source_all_smaller_of_one θ level hlevel hsource
  obtain ⟨ρ, σ, σ', σ₁, τ, hρ, hgap, hσσ, hσσ₁, hτ, hτθ, hmargin, hupper⟩ :=
    generic_source_level_exponents θ level (by linarith) hlevel
  have hθpos : 0 < θ := by linarith
  obtain ⟨hFullO,hHalfO⟩ := integer_source_supplies_root_cutoffs θ level ρ σ'
    hθpos hθ hρ (lt_trans hgap hσσ) (lt_trans hσσ₁ hupper) hs
  have hFull : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
          Real.exp (θ*L)) * L^T) atTop (𝓝 0) := by
    intro T
    apply tendsto_normalized_of_arbitrary_power_savings _ _ ?_ ?_ ?_ T
    · exact Filter.Eventually.of_forall (fun L => Finset.sum_nonneg (fun q hq => max_mangoldt_block_error_nonneg _ _ _))
    · exact Filter.Eventually.of_forall (fun L => Real.exp_pos _)
    · simpa only [squarefreeCorrelationModuli] using hFullO
  have hHalf : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0) := by
    intro T
    apply tendsto_normalized_of_arbitrary_power_savings _ _ ?_ ?_ ?_ T
    · exact Filter.Eventually.of_forall (fun L => Finset.sum_nonneg (fun q hq => max_mangoldt_block_error_nonneg _ _ _))
    · exact Filter.Eventually.of_forall (fun L => by positivity)
    · simpa only [squarefreeCorrelationModuli] using hHalfO
  obtain ⟨δs,hδs,hsmall⟩ := small_divergent_radius_uniform_constant_of_single_source θ level hlevel hθlow hθ hsource C hC
  obtain ⟨δl,hδl,hlarge⟩ := large_real_radius_uniform_constant_of_distribution_savings ρ σ θ τ C
    hρ hgap hθ hτ hτθ (by linarith) hC hHalf (full_modulus_one_saving_of_cutoff σ' θ (hFull 0))
  refine ⟨min δs δl,lt_min hδs hδl,?_⟩
  intro d hd hcap
  let ds : ℝ → ℝ := fun L => min (d L) (L^2)
  let dl : ℝ → ℝ := fun L => max (d L) (L^2)
  let R : ℝ → ℕ := fun L => ⌊ds L⌋₊
  have hsdiv : Tendsto (fun L : ℝ => ds L/L) atTop atTop := clipped_radius_ratio_tendsto d hd
  have hR := direct_floor_ratio_tendsto ds hsdiv
  have hRupper : ∀ᶠ L : ℝ in atTop, (R L:ℝ) ≤ L^2 := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    by_cases h : 0 ≤ ds L
    · exact (Nat.floor_le h).trans (min_le_right _ _)
    · simp only [R,Nat.floor_eq_zero.mpr (by linarith : ds L < 1),Nat.cast_zero]
      positivity
  have hlbounds : ∀ᶠ L : ℝ in atTop, L^2 ≤ dl L ∧ dl L ≤ Real.exp L := by
    filter_upwards [hcap,(Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop 1,
      eventually_ge_atTop (1:ℝ)] with L hc he hL
    have hLpos : 0 < L := by linarith
    have hle : L^2 ≤ Real.exp L := by simpa using (le_div_iff₀ (sq_pos_of_pos hLpos)).mp he
    exact ⟨le_max_right _ _, max_le hc hle⟩
  have hsmallR := hsmall R hR hRupper
  have hlargeR := hlarge dl hlbounds
  have hlog := Real.tendsto_log_atTop.comp hR
  have hdouble := Real.tendsto_log_atTop.comp hlog
  filter_upwards [hsmallR,hlargeR,hR.eventually_ge_atTop 2,hlog.eventually_ge_atTop 1,
    hdouble.eventually_ge_atTop 1,hd.eventually_ge_atTop (Real.exp (Real.exp 1)),
    eventually_ge_atTop (1:ℝ)] with L hsmallL hlargeL hfloor hlogL hdoubleL hratio hL H hH hb
  simp only [Function.comp_apply] at hlogL hdoubleL
  have hLpos : 0 < L := by linarith
  have hlogd : Real.exp 1 ≤ Real.log (d L/L) := by
    have hh := Real.log_le_log (Real.exp_pos _) hratio
    simpa only [Real.log_exp] using hh
  have hg : 0 < Real.log (Real.log (d L/L)) := by
    have hh := Real.log_le_log (Real.exp_pos _) hlogd
    have h1 : (0:ℝ) < 1 := by norm_num
    exact h1.trans_le (by simpa only [Real.log_exp] using hh)
  by_cases h : d L ≤ L^2
  · have he : ds L = d L := min_eq_left h
    have hd0 : 0 ≤ d L := by
      have hh : 0 < d L/L := (Real.exp_pos _).trans_le hratio
      exact ((div_pos_iff_of_pos_right hLpos).mp hh).le
    have hH' := admissible_natAbs_bound (d L) hd0 H hH
    have hRfloor : ∀ a ∈ H, a.natAbs ≤ R L := by
      intro a ha
      simpa only [R,he] using (hH' a ha).2
    have hfloorle : (R L:ℝ)/L ≤ d L/L := div_le_div_of_nonneg_right (by simpa only [R,he] using Nat.floor_le hd0) hLpos.le
    have hinner := Real.log_le_log (show 0 < (R L:ℝ)/L by linarith) hfloorle
    have houter := Real.log_le_log (show 0 < Real.log ((R L:ℝ)/L) by linarith) hinner
    have hcard : (H.card:ℝ) ≤ C*L / Real.log (Real.log (d L/L)) := by
      apply (le_div_iff₀ hg).2
      have hh := (div_le_iff₀ hLpos).mp hb
      nlinarith
    have hcomp := div_le_div_of_nonneg_left (show 0 ≤ C*L by positivity)
      (show 0 < Real.log (Real.log ((R L:ℝ)/L)) by linarith) houter
    exact (min_le_left δs δl).trans (hsmallL H (fun a ha => ⟨(hH' a ha).1,hRfloor a ha⟩) (hcard.trans hcomp))
  · have he : dl L = d L := max_eq_left (le_of_not_ge h)
    have hh : AdmissibleShifts (dl L) H := by simpa only [he] using hH
    have hb' : (H.card:ℝ) ≤ C*L / Real.log (Real.log (dl L/L)) := by
      rw [he]
      apply (le_div_iff₀ hg).2
      have ht := (div_le_iff₀ hLpos).mp hb
      nlinarith
    exact (min_le_right δs δl).trans (hlargeL H hh hb')

#print axioms all_divergent_real_radii_uniform_constant_of_single_source
end PrimeShifts
