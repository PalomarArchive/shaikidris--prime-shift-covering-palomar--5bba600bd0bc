module
public import PaperBlockGeometry
public import ConditionedRealSelectedSavings
public import CorrelationRealRight
public import MomentFourthRounded
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Real paper-block geometry for the mixed-moment global error budget. -/
theorem paper_block_mixed_global_geometry (α κ θ τ : ℝ) (hα : 0 < α) (hακ : α < κ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1) (hmargin : κ+1/2 < τ)
    (half : Bool) :
    ∀ᶠ L : ℝ in atTop,
      let X := paperBlockStart half θ L
      let Y := paperBlockLength half θ L
      let K := paperCorrelationCutoff α L
      0 ≤ X ∧ 1 ≤ Y ∧ 2 ≤ K ∧ 1 ≤ Real.log K ∧ 1 ≤ 2*L ∧
      Real.log K ≤ 2*L ∧ Real.log (((⌊X⌋₊+⌈Y⌉₊+1:ℕ):ℝ)) ≤ 2*L ∧ (K:ℝ) ≤ Y ∧
      (∀ p ∈ primesInBlock X Y, p.Prime ∧ X ≤ p ∧ (p:ℝ) ≤ X+Y) := by
  have hf := real_full_correlation_geometry α κ θ τ hα hακ hτ hτθ hθ hmargin
  have hh := real_right_half_correlation_geometry α κ θ τ hα hακ hτ hτθ hθ hmargin
  filter_upwards [hf,hh,eventually_ge_atTop (1:ℝ)] with L hf hh hL
  cases half with
  | false =>
    have hX : 0 ≤ Real.exp L := (Real.exp_pos _).le
    have hY : 0 ≤ Real.exp (θ*L) := (Real.exp_pos _).le
    simp only [paperBlockStart,paperBlockLength,Bool.false_eq_true,ite_false]
    refine ⟨hX,hf.2.2.2.2.1,hf.2.1,hf.2.2.2.2.2.1,by linarith,
      hf.2.2.2.2.2.2.1,hf.2.2.2.2.2.2.2,hf.2.2.2.1,?_⟩
    exact fun p hp => prime_in_real_block_bounds _ _ hX hY p hp
  | true =>
    simp only [paperBlockStart,paperBlockLength,ite_true]
    refine ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.2.2.1,by linarith,
      hh.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2,hh.2.2.2.2.1,?_⟩
    exact fun p hp => prime_in_real_block_bounds _ _ hh.1 (by linarith [hh.2.1]) p hp

/-- The fourth-power divisor cutoff lies below every source prime on either
paper block when the exponent is strictly below one. -/
theorem paper_block_fourth_cutoff_lt_source (η σ θ : ℝ) (hη : 0 < η)
    (hgap : (η+η)+(η+η) < σ) (hσ : σ < 1) (half : Bool) :
    ∀ᶠ L : ℝ in atTop, ∀ p ∈ primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L),
      (⌈Real.exp (η*L)⌉₊)^4 < p := by
  filter_upwards [rounded_four_divisor_level_bounds η σ hη hgap,eventually_ge_atTop (1:ℝ)] with L hd hL p hp
  have hX : 0 ≤ paperBlockStart half θ L := by cases half <;> simp [paperBlockStart] <;> positivity
  have hY : 0 ≤ paperBlockLength half θ L := by cases half <;> simp [paperBlockLength] <;> positivity
  have hp' := (prime_in_real_block_bounds _ _ hX hY p hp).2.1
  have hsource : Real.exp L ≤ (p:ℝ) := by
    cases half <;> simp only [paperBlockStart,Bool.false_eq_true,ite_false,ite_true] at hp'
    · exact hp'
    · have := Real.exp_pos (θ*L); linarith
  have hlt : Real.exp (σ*L) < Real.exp L := Real.exp_lt_exp.mpr (by nlinarith)
  exact_mod_cast (lt_of_le_of_lt hd.2.2 (lt_of_lt_of_le hlt hsource))

#print axioms paper_block_mixed_global_geometry
#print axioms paper_block_fourth_cutoff_lt_source
end PrimeShifts
