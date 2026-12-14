module
public import LargeRadiusHalfMarkedSaving
public import MomentClassBound
public import MomentMarkedClassAssembled
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The large-radius shift budget supplies uniform coefficient bounds,
cutoff growth, and both list-size controls for the marked moment. -/
theorem large_radius_marked_coefficient_inputs
    (B : ℝ) (hB : 0 ≤ B) (J : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hD : ∀ᶠ L : ℝ in atTop, L^2 ≤ (D L:ℝ))
    (hbudget : ∀ᶠ L : ℝ in atTop,
      ((J L).card:ℝ) ≤ B*L / Real.log (Real.log ((D L:ℝ)/L)))
    (hshifts : ∀ᶠ L : ℝ in atTop,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D L ∧ (∀ a ∈ J L, |a| ≤ D L) ∧ (D L:ℝ) ≤ Real.exp L) :
    ∃ C : ℝ, 0 ≤ C ∧
      Tendsto (fun L : ℝ => ⌊Real.log (D L:ℝ)/4⌋₊) atTop atTop ∧
      (∀ᶠ L : ℝ in atTop, ((J L).card:ℝ) ≤ C*L ∧
        (J L).card * ((∏ p ∈ primeCutoff (⌊Real.log (D L:ℝ)/4⌋₊), (p:ℝ)/((p:ℝ)-1))/L) ≤ C) ∧
      (∀ j : ℕ, ∃ Kbound : ℝ, ∀ᶠ L : ℝ in atTop, ∃ D' : ℤ,
        (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D' ∧ (∀ a ∈ J L, |a| ≤ D') ∧
        3 ≤ ⌊Real.log (D L:ℝ)/4⌋₊ ∧
        Real.log (2*(D':ℝ)) ≤ 16*(⌊Real.log (D L:ℝ)/4⌋₊:ℕ) ∧ 0 < L ∧
        momentClassCoefficient (J L) ⌊Real.log (D L:ℝ)/4⌋₊ (j+1) L ≤ Kbound) := by
  let R : ℝ → ℝ := fun L => (D L:ℝ)
  let K : ℝ → ℕ := fun L => ⌊Real.log (R L)/4⌋₊
  have hD' : ∀ᶠ L : ℝ in atTop, L^2 ≤ R L := hD
  have hK : Tendsto K atTop atTop := radius_cutoff_tendsto R hD'
  obtain ⟨C,hC,hsize⟩ := fourth_radius_shift_budgets D J B hB hD hbudget
  refine ⟨C,hC,hK,?_,?_⟩
  · filter_upwards [hsize] with L h
    exact ⟨h.2,h.1⟩
  · intro j
    refine ⟨C^(j+1)/(Nat.factorial (j+1):ℝ),?_⟩
    filter_upwards [hsize,hshifts,hD',hK.eventually_ge_atTop 3,
      eventually_ge_atTop (Real.exp 4)] with L hs hsh hd hk hL
    have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL
    have hscale := radius_cutoff_controls_discriminant L (R L) hL hd
    have hcoef := (moment_class_coefficient_size_bound (J L) (K L) (j+1) L C hLpos hs.1).2
    exact ⟨D L,hsh.1,hsh.2.1,hsh.2.2.1,hk,hscale,hLpos,hcoef⟩

#print axioms large_radius_marked_coefficient_inputs
end PrimeShifts
