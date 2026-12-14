module
public import DistributionIntegerDominates
public import DistributionIntegerCutoff
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- A source maximal-sum hypothesis at integer floor(2 exp L) supplies both
actual project block bounds. The source estimate itself is an assumption. -/
theorem integer_source_supplies_mangoldt_blocks
    (θ σ ψ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hgap : σ < ψ)
    (hsource : ∀ k : ℕ, ∃ B K : ℝ, 0 ≤ B ∧ 0 ≤ K ∧
      ∀ᶠ L : ℝ in atTop,
        let T : ℝ := ⌊2*Real.exp L⌋₊
        (∑ q ∈ Finset.Icc 1 ⌊T^ψ / (Real.log T)^B⌋₊,
          sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
          K*(T^θ/(Real.log T)^k)) :
    ∀ k : ℕ, ∃ Kfull Khalf : ℝ,
      ∀ᶠ L : ℝ in atTop,
        (∑ q ∈ (Finset.Icc 1 ⌈Real.exp (σ*L)⌉₊).filter Squarefree,
          maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) ≤
          Kfull*(Real.exp (θ*L)/L^k) ∧
        (∑ q ∈ (Finset.Icc 1 ⌈Real.exp (σ*L)⌉₊).filter Squarefree,
          maxMangoldtBlockError (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) ≤
          Khalf*((Real.exp (θ*L)/2)/L^k) := by
  classical
  intro k
  obtain ⟨B,K,hB,hK,hsourceK⟩ := hsource k
  refine ⟨2*K,4*K,?_⟩
  filter_upwards [integer_source_full_half_geometry θ hθ hθ1,
    integer_source_dominates_mangoldt_blocks θ hθ hθ1,
    target_cutoff_le_integer_source σ ψ B hσ hgap hB,
    hsourceK,eventually_ge_atTop (1:ℝ)] with L hg hd hc hs hL
  let T : ℝ := ⌊2*Real.exp L⌋₊
  let H := T^θ
  let Y := Real.exp (θ*L)
  let M := fun q => sourceWindowMaximum sourceMangoldtKernel T H q
  let A := (Finset.Icc 1 ⌈Real.exp (σ*L)⌉₊).filter Squarefree
  let S := Finset.Icc 1 ⌊T^ψ/(Real.log T)^B⌋₊
  have hsub : A ⊆ S := by
    intro q hq
    obtain ⟨hq,_⟩ := Finset.mem_filter.mp hq
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hq
    exact Finset.mem_Icc.mpr ⟨hlo,hhi.trans hc⟩
  have hfullsum : (∑ q ∈ A, maxMangoldtBlockError (Real.exp L) Y q) ≤ ∑ q ∈ S, M q := by
    calc
      _ ≤ ∑ q ∈ A, M q := Finset.sum_le_sum (fun q _ => (hd q).2.1)
      _ ≤ ∑ q ∈ S, M q := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => (hd q).1)
  have hhalfsum : (∑ q ∈ A, maxMangoldtBlockError (Real.exp L+Y/2) (Y/2) q) ≤ ∑ q ∈ S, M q := by
    calc
      _ ≤ ∑ q ∈ A, M q := Finset.sum_le_sum (fun q _ => (hd q).2.2)
      _ ≤ ∑ q ∈ S, M q := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => (hd q).1)
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos L) hg.2.1
  have hHnon : 0 ≤ H := (Real.rpow_pos_of_pos hTpos θ).le
  have hHhi : H ≤ 2*Y := hg.2.2.2.2.2.2.2.1
  have hlog : L ≤ Real.log T := hg.2.2.2.2.2.2.2.2.1
  have hpow : L^k ≤ (Real.log T)^k := by gcongr
  have hp : 0 < L^k := pow_pos (by linarith) _
  have hdiv : H/(Real.log T)^k ≤ (2*Y)/L^k := by
    calc
      _ ≤ H/L^k := div_le_div_of_nonneg_left hHnon hp hpow
      _ ≤ (2*Y)/L^k := div_le_div_of_nonneg_right hHhi hp.le
  have hmul := mul_le_mul_of_nonneg_left hdiv hK
  have hnorm : K*(H/(Real.log T)^k) ≤ (2*K)*(Y/L^k) := by
    convert hmul using 1 <;> ring
  have hnormhalf : K*(H/(Real.log T)^k) ≤ (4*K)*((Y/2)/L^k) := by
    convert hnorm using 1 <;> ring
  exact ⟨hfullsum.trans (hs.trans hnorm), hhalfsum.trans (hs.trans hnormhalf)⟩

#print axioms integer_source_supplies_mangoldt_blocks
end PrimeShifts
