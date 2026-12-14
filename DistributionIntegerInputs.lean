module
public import DistributionIntegerTransfer
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Integer source supremum bounds at all sublevel exponents give the two
project discrepancy inputs at all smaller cutoffs. -/
theorem integer_source_gives_common_cutoff_inputs
    (θ level : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < level →
      ∀ k : ℕ, ∃ B K : ℝ, 0 ≤ B ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^B⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k)) :
    ∀ σ : ℝ, 0 < σ → σ < level →
      (∀ k : ℕ, ∃ K : ℝ, ∀ᶠ L : ℝ in atTop,
        (∑ q ∈ (Finset.Icc 1 ⌈Real.exp (σ*L)⌉₊).filter Squarefree,
          maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) ≤
          K*(Real.exp (θ*L)/L^k)) ∧
      (∀ k : ℕ, ∃ K : ℝ, ∀ᶠ L : ℝ in atTop,
        (∑ q ∈ (Finset.Icc 1 ⌈Real.exp (σ*L)⌉₊).filter Squarefree,
          maxMangoldtBlockError (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) ≤
          K*((Real.exp (θ*L)/2)/L^k)) := by
  intro σ hσ hσlevel
  let ψ := (σ+level)/2
  have hψ : 0 < ψ := by dsimp [ψ]; linarith
  have hψlevel : ψ < level := by dsimp [ψ]; linarith
  have hgap : σ < ψ := by dsimp [ψ]; linarith
  have hb := integer_source_supplies_mangoldt_blocks θ σ ψ hθ hθ1 hσ hgap
    (hsource ψ hψ hψlevel)
  constructor
  · intro k
    obtain ⟨Kfull,Khalf,hk⟩ := hb k
    exact ⟨Kfull,hk.mono (fun _ h => h.1)⟩
  · intro k
    obtain ⟨Kfull,Khalf,hk⟩ := hb k
    exact ⟨Khalf,hk.mono (fun _ h => h.2)⟩

#print axioms integer_source_gives_common_cutoff_inputs
end PrimeShifts
