module
public import DistributionIntegerGeometry
public import DistributionMangoldtBounded
public import DistributionMangoldtIdentity
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- The actual source-window supremum at the rounded integer scale dominates
both target blocks. This does not assert a source distribution estimate. -/
theorem integer_source_dominates_mangoldt_blocks (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∀ᶠ L : ℝ in atTop, ∀ q,
      let T : ℝ := ⌊2*Real.exp L⌋₊
      let H := T^θ
      let M := sourceWindowMaximum sourceMangoldtKernel T H q
      0 ≤ M ∧
      maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q ≤ M ∧
      maxMangoldtBlockError (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q ≤ M := by
  classical
  filter_upwards [integer_source_full_half_geometry θ hθ hθ1] with L hg
  intro q
  let T : ℝ := ⌊2*Real.exp L⌋₊
  let H := T^θ
  let M := sourceWindowMaximum sourceMangoldtKernel T H q
  have hT : 0 < T := lt_of_lt_of_le (Real.exp_pos L) hg.2.1
  have hb : BddAbove (sourceWindowValues sourceMangoldtKernel T H q) :=
    mangoldt_source_window_bdd T H (Real.rpow_pos_of_pos hT θ).le q
  have hM : 0 ≤ M := source_window_maximum_nonneg _ _ _ _ hb
  have hf : reducedKernelMaximum sourceMangoldtKernel (Real.exp L) (Real.exp (θ*L)) q ≤ M := by
    unfold reducedKernelMaximum
    apply Finset.sup'_le
    intro a ha
    split_ifs with hg'
    · exact source_window_error_le_maximum _ T H q a _ _ hb hg'.1 hg'.2 hg.1 hg.2.1
        (Real.exp_pos _).le hg.2.2.2.2.2.2.1
    · exact hM
  have hh : reducedKernelMaximum sourceMangoldtKernel (Real.exp L+Real.exp (θ*L)/2)
      (Real.exp (θ*L)/2) q ≤ M := by
    unfold reducedKernelMaximum
    apply Finset.sup'_le
    intro a ha
    split_ifs with hg'
    · exact source_window_error_le_maximum _ T H q a _ _ hb hg'.1 hg'.2 hg.2.2.1 hg.2.2.2.1
        (by positivity) (hg.2.2.2.2.2.1.trans hg.2.2.2.2.2.2.1)
    · exact hM
  exact ⟨hM, by simpa only [source_mangoldt_maximum_eq] using hf,
    by simpa only [source_mangoldt_maximum_eq] using hh⟩

#print axioms integer_source_dominates_mangoldt_blocks
end PrimeShifts
