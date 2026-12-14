module
public import DistributionMangoldtSource
public import MangoldtBlockCore
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- The source kernel is exactly the existing von Mangoldt residue error. -/
theorem source_mangoldt_kernel_eq (X Y : ℝ) (q a : ℕ) :
    sourceMangoldtKernel X Y q a = mangoldtBlockResidue X Y q a - Y/q.totient := by
  rfl

/-- The reduced-kernel maximum is exactly the established project discrepancy. -/
theorem source_mangoldt_maximum_eq (X Y : ℝ) (q : ℕ) :
    reducedKernelMaximum sourceMangoldtKernel X Y q = maxMangoldtBlockError X Y q := by
  rfl

/-- The source-window bound supplies the existing full- and half-block
von Mangoldt discrepancy sums. The source estimate remains a hypothesis. -/
theorem actual_mangoldt_source_supplies_full_half
    (θ σ ψ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hσ : 0 < σ) (hgap : σ < ψ)
    (M : ℝ → ℕ → ℝ) (hM : ∀ L q, 0 ≤ M L q)
    (hwindow : ∀ L q a z h,
      a < q → a.Coprime q → (2*Real.exp L)/2 ≤ z → z ≤ 2*Real.exp L →
      0 ≤ h → h ≤ (2*Real.exp L)^θ →
        |mangoldtBlockResidue z h q a - h/q.totient| ≤ M L q)
    (hsource : ∀ T : ℕ, ∃ B K : ℝ, 0 ≤ B ∧ 0 ≤ K ∧
      ∀ᶠ L : ℝ in atTop,
        (∑ q ∈ Finset.Icc 1 ⌊(2*Real.exp L)^ψ / (Real.log (2*Real.exp L))^B⌋₊,
          M L q) ≤ K*((2*Real.exp L)^θ/(Real.log (2*Real.exp L))^T)) :
    ∀ T : ℕ, ∃ Kfull Khalf : ℝ,
      ∀ᶠ L : ℝ in atTop,
        (∑ q ∈ (Finset.Icc 1 ⌈Real.exp (σ*L)⌉₊).filter Squarefree,
          maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) ≤
          Kfull*(Real.exp (θ*L)/L^T) ∧
        (∑ q ∈ (Finset.Icc 1 ⌈Real.exp (σ*L)⌉₊).filter Squarefree,
          maxMangoldtBlockError (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) ≤
          Khalf*((Real.exp (θ*L)/2)/L^T) := by
  have hwindow' : ∀ L q a z h,
      a < q → a.Coprime q → (2*Real.exp L)/2 ≤ z → z ≤ 2*Real.exp L →
      0 ≤ h → h ≤ (2*Real.exp L)^θ → |sourceMangoldtKernel z h q a| ≤ M L q := by
    intro L q a z h ha hc hzlo hzhi hhlo hhhi
    simpa only [source_mangoldt_kernel_eq] using hwindow L q a z h ha hc hzlo hzhi hhlo hhhi
  have hh := mangoldt_source_window_supplies_full_half θ σ ψ hθ hθ1 hσ hgap M hM hwindow' hsource
  simpa only [source_mangoldt_maximum_eq] using hh

#print axioms source_mangoldt_kernel_eq
#print axioms source_mangoldt_maximum_eq
#print axioms actual_mangoldt_source_supplies_full_half
end PrimeShifts
