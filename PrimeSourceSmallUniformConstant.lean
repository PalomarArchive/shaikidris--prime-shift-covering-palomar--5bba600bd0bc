module
public import PrimeSourceUniformObstructions

@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- A single positive missed fraction works for every divergent natural radius
below L², under one short-interval source level. The eventual threshold may
depend on the radius function. -/
theorem small_divergent_radius_uniform_constant_of_single_source
    (θ level : ℝ) (hlevel : 0 < level) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1)
    (hsource : ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ᶠ L : ℝ in atTop,
        let T : ℝ := ⌊2 * Real.exp L⌋₊
        (∑ q ∈ Finset.Icc 1 ⌊T^level / (Real.log T)^C⌋₊,
          sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
          K * (T^θ / (Real.log T)^k))
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (R : ℝ → ℕ),
      Tendsto (fun L : ℝ => (R L:ℝ)/L) atTop atTop →
      (∀ᶠ L : ℝ in atTop, (R L:ℝ) ≤ L^2) →
      ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
        (∀ a ∈ H, a ≠ 0 ∧ a.natAbs ≤ R L) →
        (H.card:ℝ) ≤ C*L / Real.log (Real.log ((R L:ℝ)/L)) →
        δ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \ coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
          (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  have hs := integer_source_all_smaller_of_one θ level hlevel hsource
  obtain ⟨A,hA,hweight⟩ := radius_dependent_shift_weight_budget
  let C0 : ℝ := 4*A*(6*C+2)+1
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  let D : ℝ → ℤ := fun L => (⌊L^2⌋₊ : ℤ)
  have hD : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    have hsq : 1 ≤ L^2 := by nlinarith
    have hfloor : 1 ≤ ⌊L^2⌋₊ := by
      apply Nat.le_floor
      simpa only [Nat.cast_one] using hsq
    refine ⟨by linarith,?_,?_⟩
    · dsimp [D]; exact_mod_cast hfloor
    · simpa only [D,Int.cast_natCast] using Nat.floor_le (sq_nonneg L)
  obtain ⟨δ,hδ,hout⟩ := paper_block_uniform_obstruction_prepared_of_integer_source_level
    θ level hlevel hθlow hθ false C0 hC0 D hD hs
  have hout' := hout
  simp only [paperBlockStart, paperBlockLength, Bool.false_eq_true, ↓reduceIte] at hout'
  refine ⟨δ,hδ,?_⟩
  intro R hR hcap
  have hlog := Real.tendsto_log_atTop.comp hR
  have hdouble := Real.tendsto_log_atTop.comp hlog
  filter_upwards [hout',hcap,hR.eventually_ge_atTop 1,hlog.eventually_ge_atTop 1,
    hdouble.eventually_ge_atTop 1,hdouble.eventually_ge_atTop C,
    eventually_ge_atTop (1:ℝ)] with L ho hc hr hl hd hCdom hL H hH hbudget
  have hLpos : 0 < L := by linarith
  have hLR : L ≤ (R L:ℝ) := (one_le_div hLpos).mp hr
  have hRfloor : R L ≤ ⌊L^2⌋₊ := Nat.le_floor hc
  apply ho H
  · intro a ha
    refine ⟨(hH a ha).1,?_⟩
    change |a| ≤ (⌊L^2⌋₊:ℤ)
    rw [← Int.natCast_natAbs]
    exact_mod_cast (hH a ha).2.trans hRfloor
  · by_cases hne : H.Nonempty
    · have hh := hweight L C (smallRadiusCutoff L) (R L) H hLpos hLR hC hne hH hl hd hCdom hbudget
      have hc' : A*(6*C+2)*L ≤ C0*L/4 := by dsimp [C0]; nlinarith
      exact hh.trans hc'
    · have he : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst H
      simp only [Finset.sum_empty]
      positivity

#print axioms small_divergent_radius_uniform_constant_of_single_source
end PrimeShifts
