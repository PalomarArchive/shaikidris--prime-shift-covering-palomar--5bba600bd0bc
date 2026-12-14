module
public import PrimeSourceUniformObstructions

@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- The bounded-radius obstruction has one constant for every radius at each
large scale, not merely one constant per radius function. The short-interval
source estimate remains an explicit hypothesis. -/
theorem bounded_radius_uniform_constant_of_single_integer_source_level
    (θ level : ℝ) (hlevel : 0 < level) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1)
    (hsource : ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ᶠ L : ℝ in atTop,
        let T : ℝ := ⌊2 * Real.exp L⌋₊
        (∑ q ∈ Finset.Icc 1 ⌊T^level / (Real.log T)^C⌋₊,
          sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
          K * (T^θ / (Real.log T)^k))
    (B : ℝ) (hB : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ R : ℝ,
      R/L ≤ B → ∀ H : Finset ℤ,
      AdmissibleShifts R H →
      δ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \ coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
        (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  let d : ℝ → ℝ := fun L => max 1 (B*L)
  have hd : ∀ᶠ L : ℝ in atTop, 1 ≤ d L := Filter.Eventually.of_forall (fun L => le_max_left _ _)
  have hu := uniform_obstructions_of_single_integer_source_level θ level hlevel hθlow hθ hsource
  obtain ⟨δ,hδ,hbound⟩ := hu.2 (B+1) (by linarith) d hd
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hbound,eventually_ge_atTop (1:ℝ)] with L hboundL hL
  have hLpos : 0 < L := by linarith
  have hdBound : d L/L ≤ B+1 := by
    apply (div_le_iff₀ hLpos).2
    dsimp [d]
    apply max_le <;> nlinarith
  have hbase := hboundL hdBound
  intro R hR H hH
  have hRd : R ≤ d L := by
    have hh := (div_le_iff₀ hLpos).mp hR
    exact hh.trans (le_max_right _ _)
  apply hbase H
  intro h hh
  exact ⟨(hH h hh).1, (hH h hh).2.trans hRd⟩

#print axioms bounded_radius_uniform_constant_of_single_integer_source_level
end PrimeShifts
