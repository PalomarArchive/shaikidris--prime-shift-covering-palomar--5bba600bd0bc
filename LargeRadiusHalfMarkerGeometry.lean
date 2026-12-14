module
public import LargeRadiusHalfSecondRealSaving
public import MomentWeightedMarker
public import MomentConditionedMarkedAdmissible
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The actual right-half source and signed targets satisfy the marker
support and cutoff inputs uniformly, including for targets outside the block. -/
theorem right_half_marker_base_geometry
    (ρ σ θ : ℝ) (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ)
    (hστ : σ < θ) (hθ : θ ≤ 1) (G : ℝ → ℝ) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hshifts : ∀ᶠ L : ℝ in atTop,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D L ∧ (∀ a ∈ J L, |a| ≤ D L) ∧ (D L:ℝ) ≤ Real.exp L) :
    ∀ᶠ L : ℝ in atTop,
      let N := ⌈Real.exp (ρ*L)⌉₊
      let P := primesInBlock (rightHalfStart θ L:ℝ) (rightHalfLength θ L:ℝ)
      0 < L ∧ 1 ≤ N ∧ 0 < (rightHalfLength θ L:ℝ) ∧ Real.exp (ρ*L) ≤ N ∧
      (∀ d : ℕ, N < d → G (Real.log d / L) = 0) ∧
      (∀ n ∈ P, 1 ≤ n) ∧
      (∀ n ∈ P, ∀ a ∈ J L,
        (n:ℤ)+a = ((((n:ℤ)+a).toNat:ℕ):ℤ) ∧ N < ((n:ℤ)+a).toNat) := by
  have hρθ : ρ < θ := by linarith
  filter_upwards [right_half_four_interval_geometry ρ σ θ hρ hgap hστ hθ,
    right_half_targets_above_divisor_level ρ θ hρ hρθ,
    hshifts,eventually_gt_atTop (0:ℝ)] with L hg ht hs hL
  obtain ⟨hN,hN4,hlog4,hL2,hlogup,htop,hNY,hXlow,hYX⟩ := hg
  have hNpos : 1 ≤ ⌈Real.exp (ρ*L)⌉₊ := by
    have hh : (0:ℝ) < (⌈Real.exp (ρ*L)⌉₊:ℝ) := (Real.exp_pos _).trans_le hN
    exact_mod_cast (show 0 < ⌈Real.exp (ρ*L)⌉₊ by exact_mod_cast hh)
  have hYpos : (0:ℝ) < rightHalfLength θ L := by
    have hh : 0 < rightHalfLength θ L := by omega
    exact_mod_cast hh
  refine ⟨hL,hNpos,hYpos,hN,marker_support_from_simplex _ L ρ G hL hN hGs,?_,?_⟩
  · intro n hn
    have hp : n.Prime := (Finset.mem_filter.mp hn).2
    exact hp.one_le
  · intro n hn a ha
    exact ht (D L) (J L) hs.2.2.2 hs.2.2.1 n hn a ha

/-- Marked off-diagonal index pairs remain inside the erased list, with
all coordinates and the diagonal sublists inheriting the shift bounds. -/
theorem marked_index_families_on_erased_list
    (J : Finset ℤ) (a D : ℤ) (j k : ℕ) (ha : a ∈ J)
    (hshift : ∀ x ∈ J, x ≠ 0 ∧ |x| ≤ D) :
    let Q := markedDimensionOffPairs (J.erase a) j k
    Q ⊆ (J.erase a).powerset.product (J.erase a).powerset ∧
    (∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ a ∉ p.1 ∧ a ∉ p.2 ∧ p.1 ≠ p.2) ∧
    (∀ p ∈ Q, (∀ t, markedPairShift j k a p t ≠ 0) ∧
      (∀ t, |markedPairShift j k a p t| ≤ D)) ∧
    (∀ S ∈ (J.erase a).powersetCard j,
      (∀ i, markedShift a (markedSubsetList j S) i ≠ 0) ∧
      (∀ i, |markedShift a (markedSubsetList j S) i| ≤ D)) := by
  have hh := marked_off_pairs_admissible J a D j k ha hshift
  refine ⟨?_,hh.2.1,hh.2.2,marked_diagonal_subsets_admissible J a D j ha hshift⟩
  intro p hp
  have hp' : p ∈ (dimensionPairFamily (J.erase a) j k).filter (fun p => p.1 ≠ p.2) := hp
  obtain ⟨hp',_⟩ := Finset.mem_filter.mp hp'
  obtain ⟨hS,hT⟩ := Finset.mem_product.mp hp'
  exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hS).1,(Finset.mem_filter.mp hT).1⟩

#print axioms marked_index_families_on_erased_list
#print axioms right_half_marker_base_geometry
end PrimeShifts
