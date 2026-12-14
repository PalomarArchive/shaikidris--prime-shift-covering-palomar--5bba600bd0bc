module
public import CorrelationDensityAsymptotic
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory
open scoped SchwartzMap

/-- Equality-pattern equivalent tuples induce the same nonempty coordinate
subsets; their actual integer shift values are irrelevant to the kernel. -/
theorem shiftSubsetFamily_eq_of_pattern {m : ℕ} (h g : Fin m → ℤ)
    (hp : ∀ i j, h i = h j ↔ g i = g j) :
    shiftSubsetFamily h = shiftSubsetFamily g := by
  classical
  ext U
  simp only [shiftSubsetFamily, mem_filter, mem_powerset, subset_univ, true_and]
  constructor
  · rintro ⟨i,hi,hs⟩
    exact ⟨i,hi,fun j hj => (hp j i).mp (hs j hj)⟩
  · rintro ⟨i,hi,hs⟩
    exact ⟨i,hi,fun j hj => (hp j i).mpr (hs j hj)⟩

/-- The main-term kernel depends only on the equality pattern. -/
theorem repeatedCoordinateKernel_eq_of_pattern {m : ℕ} (h g : Fin m → ℤ)
    (hp : ∀ i j, h i = h j ↔ g i = g j) :
    repeatedCoordinateKernel h = repeatedCoordinateKernel g := by
  funext y
  simp only [repeatedCoordinateKernel, shiftSubsetFamily_eq_of_pattern h g hp]

/-- The power of L is also determined by the equality pattern. -/
theorem shiftValues_card_eq_of_pattern {m : ℕ} (h g : Fin m → ℤ)
    (hp : ∀ i j, h i = h j ↔ g i = g j) :
    (shiftValues h).card = (shiftValues g).card := by
  have hh := shiftFamily_pole_exponent m h
  have hg := shiftFamily_pole_exponent m g
  rw [shiftSubsetFamily_eq_of_pattern h g hp] at hh
  exact_mod_cast hh.symm.trans hg

/-- The integrated kernel coefficient in the density estimate is constant
on each equality pattern. -/
theorem kernelCoefficient_eq_of_pattern {m : ℕ}
    (μ : Measure (Fin m → ℝ)) (W : 𝓢((Fin m → ℝ), ℂ)) (h g : Fin m → ℤ)
    (hp : ∀ i j, h i = h j ↔ g i = g j) :
    (∫ y, W y * repeatedCoordinateKernel h y ∂μ) =
      ∫ y, W y * repeatedCoordinateKernel g y ∂μ := by
  rw [repeatedCoordinateKernel_eq_of_pattern h g hp]

#print axioms kernelCoefficient_eq_of_pattern
#print axioms shiftValues_card_eq_of_pattern
end PrimeShifts
