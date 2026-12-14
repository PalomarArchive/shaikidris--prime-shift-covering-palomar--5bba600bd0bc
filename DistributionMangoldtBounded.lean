module
public import DistributionWindowSupremum
public import DistributionMangoldtSource
@[expose] public section
namespace PrimeShifts
open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction.vonMangoldt

/-- The actual von Mangoldt error values on a bounded source window have
an explicit finite upper bound, uniformly in residue and block endpoints. -/
theorem mangoldt_source_window_bdd (T H : ℝ) (hH : 0 ≤ H) (q : ℕ) :
    BddAbove (sourceWindowValues sourceMangoldtKernel T H q) := by
  classical
  let R := Finset.Icc 0 ⌊T+H⌋₊
  let Z : ℝ := ∑ n ∈ R, vonMangoldt n
  have hZ : 0 ≤ Z := Finset.sum_nonneg (fun n hn => vonMangoldt_nonneg)
  refine ⟨Z+H,?_⟩
  intro r hr
  rcases hr with hr0 | ⟨a,z,h,ha,hc,hzlo,hzhi,hhlo,hhhi,rfl⟩
  · rw [hr0]
    linarith
  · let S := (Finset.Ioc ⌊z⌋₊ ⌊z+h⌋₊).filter (fun n => n % q = a)
    have hsub : S ⊆ R := by
      intro n hn
      have hmem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
      have hfloor : ⌊z+h⌋₊ ≤ ⌊T+H⌋₊ := Nat.floor_mono (by linarith)
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le n,hmem.2.trans hfloor⟩
    have hsumlo : 0 ≤ ∑ n ∈ S, vonMangoldt n :=
      Finset.sum_nonneg (fun n hn => vonMangoldt_nonneg)
    have hsumhi : (∑ n ∈ S, vonMangoldt n) ≤ Z :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn hnot => vonMangoldt_nonneg)
    have hq : 0 < q := by omega
    have htot : (1:ℝ) ≤ q.totient := by
      have hh : 1 ≤ q.totient := Nat.totient_pos.mpr hq
      exact_mod_cast hh
    have hdivlo : 0 ≤ h/(q.totient:ℝ) := by positivity
    have hdivhi : h/(q.totient:ℝ) ≤ H := by
      exact (div_le_self hhlo htot).trans hhhi
    have herr : |(∑ n ∈ S, vonMangoldt n) - h/(q.totient:ℝ)| ≤ Z+H := by
      apply abs_le.mpr
      constructor <;> linarith
    simpa only [sourceMangoldtKernel, S] using herr

#print axioms mangoldt_source_window_bdd
end PrimeShifts
