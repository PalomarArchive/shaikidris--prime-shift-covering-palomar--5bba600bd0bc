module
public import PaperBlockRealRadiusSource
public import AllRadiusObstruction
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Uniform obstruction across both radius regimes, even when the radius
oscillates around L², conditional on the stated full- and half-block savings. -/
theorem all_radius_uniform_obstruction_of_source_and_savings
    (ρ σ σ' σ₁ θ τ C : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσσ₁ : σ' < σ₁) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ₁+1/2 < τ) (hθ : θ ≤ 1) (hθlow : (4:ℝ)/7 < θ)
    (hC : 0 ≤ C) (d : ℝ → ℝ)
    (hd : Tendsto (fun L : ℝ => d L/L) atTop atTop)
    (hcap : ∀ᶠ L : ℝ in atTop, d L ≤ Real.exp L)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < 2*θ-8/7 →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k))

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
  obtain ⟨δs,hδs,hsmall0⟩ := paper_block_divergent_real_radius_uniform_of_integer_source
    θ hθlow hθ false C hC ds hsdiv hsupper hsource
  have hsmall := hsmall0
  simp only [paperBlockStart, paperBlockLength, Bool.false_eq_true, ↓reduceIte] at hsmall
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
theorem bounded_radius_uniform_obstruction_of_source_and_savings
    (ρ σ σ' σ₁ θ τ B : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσσ₁ : σ' < σ₁) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ₁+1/2 < τ) (hθ : θ ≤ 1) (hθlow : (4:ℝ)/7 < θ)
    (hB : 0 < B) (d : ℝ → ℝ) (hd : ∀ᶠ L : ℝ in atTop, 1 ≤ d L)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < 2*θ-8/7 →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k))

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
  obtain ⟨δ,hδ,hbound0⟩ := paper_block_bounded_real_radius_uniform_of_integer_source
    θ hθlow hθ false B hB.le ds hsmall hsource
  have hbound := hbound0
  simp only [paperBlockStart, paperBlockLength, Bool.false_eq_true, ↓reduceIte] at hbound
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with L hb hL hratio H hH
  have hle : d L ≤ B*L := (div_le_iff₀ hL).mp hratio
  have he : ds L = d L := min_eq_left hle
  apply hb H
  simpa only [he] using hH

#print axioms all_radius_uniform_obstruction_of_source_and_savings
#print axioms bounded_radius_uniform_obstruction_of_source_and_savings
end PrimeShifts
