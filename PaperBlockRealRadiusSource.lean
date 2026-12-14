module
public import PaperBlockRadiusObstructionSource
public import SmallRadiusRealBridge
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Bounded real radii inherit the uniform missed-prime obstruction. -/
theorem paper_block_bounded_real_radius_uniform_of_integer_source
    (θ : ℝ) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1) (half : Bool) (B : ℝ)
    (hB : 0 ≤ B) (d : ℝ → ℝ)
    (hd : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ d L ∧ d L ≤ L^2 ∧ d L ≤ B*L)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < 2*θ-8/7 →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k))
 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      AdmissibleShifts (d L) H →
      δ ≤ ((primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L) \ coveredPrimes (paperBlockStart half θ L) (paperBlockLength half θ L) H).card:ℝ) /
        (primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L)).card := by
  let D : ℝ → ℤ := fun L => (⌊d L⌋₊:ℤ)
  have hD : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ (D L:ℝ) ≤ B*L := by
    filter_upwards [hd] with L h
    have hd0 : 0 ≤ d L := by linarith [h.2.1]
    have hfloor : 1 ≤ ⌊d L⌋₊ := (Nat.le_floor_iff hd0).2 (by simpa using h.2.1)
    have hle : (D L:ℝ) ≤ d L := Nat.floor_le hd0
    refine ⟨h.1,?_,hle.trans h.2.2.1,hle.trans h.2.2.2⟩
    change (1:ℤ) ≤ (⌊d L⌋₊:ℤ)
    exact_mod_cast hfloor
  obtain ⟨δ,hδ,hbound⟩ := paper_block_uniform_bounded_radius_of_integer_source θ hθlow hθ half B hB D hD hsource
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hbound,hd] with L hL hdL H hH
  apply hL H
  intro a ha
  have hh := admissible_natAbs_bound (d L) (by linarith [hdL.2.1]) H hH a ha
  refine ⟨hh.1,?_⟩
  change |a| ≤ (⌊d L⌋₊:ℤ)
  rw [← Int.natCast_natAbs]
  exact_mod_cast hh.2

/-- Divergent real radii inherit the uniform missed-prime obstruction at
the manuscript's dimensionless cardinality budget. -/
theorem paper_block_divergent_real_radius_uniform_of_integer_source
    (θ : ℝ) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1) (half : Bool) (C : ℝ)
    (hC : 0 ≤ C) (d : ℝ → ℝ)
    (hd : Tendsto (fun L : ℝ => d L/L) atTop atTop)
    (hupper : ∀ᶠ L : ℝ in atTop, d L ≤ L^2)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < 2*θ-8/7 →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k))
 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      AdmissibleShifts (d L) H →
      (H.card:ℝ) * Real.log (Real.log (d L/L)) / L ≤ C →
      δ ≤ ((primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L) \ coveredPrimes (paperBlockStart half θ L) (paperBlockLength half θ L) H).card:ℝ) /
        (primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L)).card := by
  let R : ℝ → ℕ := fun L => ⌊d L⌋₊
  have hR := direct_floor_ratio_tendsto d hd
  have hRupper : ∀ᶠ L : ℝ in atTop, (R L:ℝ) ≤ L^2 := by
    filter_upwards [hupper,eventually_ge_atTop (0:ℝ)] with L hu hL
    by_cases h : 0 ≤ d L
    · exact (Nat.floor_le h).trans hu
    · simp only [R,Nat.floor_eq_zero.mpr (by linarith : d L < 1),Nat.cast_zero]
      positivity
  obtain ⟨δ,hδ,hbound⟩ := paper_block_uniform_divergent_radius_of_integer_source θ hθlow hθ half C hC R hR hRupper hsource
  have hlog := Real.tendsto_log_atTop.comp hR
  have hdouble := Real.tendsto_log_atTop.comp hlog
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hbound,hR.eventually_ge_atTop 2,hlog.eventually_ge_atTop 1,
    hdouble.eventually_ge_atTop 1,hd.eventually_ge_atTop 2,eventually_ge_atTop (1:ℝ)]
    with L hboundL hfloor hlogL hdoubleL hdL hL H hH hbudget
  simp only [Function.comp_apply] at hlogL hdoubleL
  have hLpos : 0 < L := by linarith
  have hd0 : 0 ≤ d L := by
    have hh := (le_div_iff₀ hLpos).mp hdL
    nlinarith
  have hH' := admissible_natAbs_bound (d L) hd0 H hH
  apply hboundL H hH'
  have hfloorle : (R L:ℝ)/L ≤ d L/L := div_le_div_of_nonneg_right (Nat.floor_le hd0) hLpos.le
  have hinner := Real.log_le_log (show 0 < (R L:ℝ)/L by linarith) hfloorle
  have houter := Real.log_le_log (show 0 < Real.log ((R L:ℝ)/L) by linarith) hinner
  have hdoublepos : 0 < Real.log (Real.log (d L/L)) := by linarith
  have hcard : (H.card:ℝ) ≤ C*L / Real.log (Real.log (d L/L)) := by
    apply (le_div_iff₀ hdoublepos).2
    have hh := (div_le_iff₀ hLpos).mp hbudget
    nlinarith
  have hcomp := div_le_div_of_nonneg_left (show 0 ≤ C*L by positivity)
    (show 0 < Real.log (Real.log ((R L:ℝ)/L)) by linarith) houter
  exact hcard.trans hcomp

#print axioms paper_block_bounded_real_radius_uniform_of_integer_source
#print axioms paper_block_divergent_real_radius_uniform_of_integer_source
end PrimeShifts
