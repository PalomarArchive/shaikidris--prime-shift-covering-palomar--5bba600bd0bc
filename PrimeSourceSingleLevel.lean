module
public import DistributionMangoldtBounded

@[expose] public section

namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- A bound at one positive exponent supplies every smaller cutoff. -/
theorem integer_source_all_smaller_of_one (θ level : ℝ) (hlevel : 0 < level)
    (hsource : ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ᶠ L : ℝ in atTop,
        let T : ℝ := ⌊2 * Real.exp L⌋₊
        (∑ q ∈ Finset.Icc 1 ⌊T^level / (Real.log T)^C⌋₊,
          sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
          K * (T^θ / (Real.log T)^k)) :
    ∀ ψ : ℝ, 0 < ψ → ψ < level → ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ᶠ L : ℝ in atTop,
        let T : ℝ := ⌊2 * Real.exp L⌋₊
        (∑ q ∈ Finset.Icc 1 ⌊T^ψ / (Real.log T)^C⌋₊,
          sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
          K * (T^θ / (Real.log T)^k) := by
  intro ψ hψ hψlevel k
  obtain ⟨C,K,hC,hK,hbound⟩ := hsource k
  refine ⟨C,K,hC,hK,?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with L hbound hL
  let T : ℝ := ⌊2 * Real.exp L⌋₊
  have hfloor : (1 : ℕ) ≤ ⌊2 * Real.exp L⌋₊ := by
    apply Nat.le_floor
    have he : 1 ≤ Real.exp L := Real.one_le_exp (by linarith)
    norm_num
    linarith
  have hT : 1 ≤ T := by
    dsimp [T]
    exact_mod_cast hfloor
  have hTpos : 0 < T := by linarith
  have hpow : T^ψ ≤ T^level := Real.rpow_le_rpow_of_exponent_le hT hψlevel.le
  have hden : 0 ≤ (Real.log T)^C := Real.rpow_nonneg (Real.log_nonneg hT) C
  have hcut : ⌊T^ψ / (Real.log T)^C⌋₊ ≤ ⌊T^level / (Real.log T)^C⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right hpow hden)
  have hsub : Finset.Icc 1 ⌊T^ψ / (Real.log T)^C⌋₊ ⊆ Finset.Icc 1 ⌊T^level / (Real.log T)^C⌋₊ := by
    intro q hq
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hq
    exact Finset.mem_Icc.mpr ⟨hlo,hhi.trans hcut⟩
  have hnon : ∀ q : ℕ, 0 ≤ sourceWindowMaximum sourceMangoldtKernel T (T^θ) q := by
    intro q
    exact source_window_maximum_nonneg _ _ _ _ (mangoldt_source_window_bdd T (T^θ) (Real.rpow_nonneg hTpos.le θ) q)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hnon q)).trans hbound

#print axioms integer_source_all_smaller_of_one
end PrimeShifts
