module
public import PaperBlockAllRadiusSource
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Both manuscript obstruction fields follow from the full- and half-block
savings, with all quantifiers transferred from L to the original X scale. -/
theorem density_one_obstructions_of_source_and_savings
    (ρ σ σ' σ₁ θ τ : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσσ₁ : σ' < σ₁) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ₁+1/2 < τ) (hθ : θ ≤ 1) (hθlow : (4:ℝ)/7 < θ)
    (D : ℝ → ℝ) (hD : ∀ᶠ x : ℝ in atTop, 1 ≤ D x)
    (hcap : ∀ᶠ x : ℝ in atTop, D x ≤ x)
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
    DensityOneObstructions θ D := by
  let d : ℝ → ℝ := fun L => D (Real.exp L)
  have hd : ∀ᶠ L : ℝ in atTop, 1 ≤ d L := Real.tendsto_exp_atTop.eventually hD
  have hc : ∀ᶠ L : ℝ in atTop, d L ≤ Real.exp L := Real.tendsto_exp_atTop.eventually hcap
  constructor
  · intro B hB
    obtain ⟨δ,hδ,hbound⟩ := bounded_radius_uniform_obstruction_of_source_and_savings
      ρ σ σ' σ₁ θ τ B hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ hθlow hB d hd hsource hFull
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
    obtain ⟨δ,hδ,hbound⟩ := all_radius_uniform_obstruction_of_source_and_savings
      ρ σ σ' σ₁ θ τ B hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ hθlow hB.le d hddiv hc hsource hFull hHalf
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

#print axioms density_one_obstructions_of_source_and_savings
end PrimeShifts
