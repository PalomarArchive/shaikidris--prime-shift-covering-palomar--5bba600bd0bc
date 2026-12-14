module
public import PaperBlockPreparedObstructionSource
public import SmallRadiusBudgetBridge
public import SmallRadiusBudgetAsymptotic
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Uniform obstruction for all sets inside a linear radius. -/
theorem paper_block_uniform_bounded_radius_of_integer_source
    (θ : ℝ) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1) (half : Bool)
    (B : ℝ) (hB : 0 ≤ B) (D : ℝ → ℤ)
    (hD : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ (D L:ℝ) ≤ B*L)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < 2*θ-8/7 →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k))
 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      (∀ a ∈ H, a ≠ 0 ∧ |a| ≤ D L) →
      let X := paperBlockStart half θ L
      let Y := paperBlockLength half θ L
      let P := primesInBlock X Y
      δ ≤ ((P \ coveredPrimes X Y H).card:ℝ)/P.card := by
  obtain ⟨A,hA,hweight⟩ := truncated_shift_weight_sum_linear_radius
  let C0 : ℝ := 4*A*B+1
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  have hd : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 :=
    hD.mono (fun L h => ⟨h.1,h.2.1,h.2.2.1⟩)
  obtain ⟨δ,hδ,hout⟩ := paper_block_uniform_obstruction_prepared_of_integer_source θ hθlow hθ half C0 hC0 D hd hsource
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hD,hout,eventually_ge_atTop (1:ℝ)] with L hd ho hL H hH
  apply ho H hH
  let R : ℕ := (D L).toNat
  have hD0 : 0 ≤ D L := by omega
  have hR : (R:ℝ) = (D L:ℝ) := by
    dsimp [R]
    exact_mod_cast Int.toNat_of_nonneg hD0
  have hH' : ∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ R := by
    intro h hh
    refine ⟨(hH h hh).1,?_⟩
    have hh' := (hH h hh).2
    have hcast : (R:ℤ) = D L := Int.toNat_of_nonneg hD0
    rw [← hcast, ← Int.natCast_natAbs] at hh'
    exact_mod_cast hh'
  have hh := hweight (smallRadiusCutoff L) R H hH'
  have hscale := mul_le_mul_of_nonneg_left (show (R:ℝ) ≤ B*L by rw [hR]; exact hd.2.2.2) hA.le
  have hcompare : A*(R:ℝ) ≤ C0*L/4 := by dsimp [C0]; nlinarith
  exact hh.trans hcompare

/-- Uniform obstruction for the manuscript's divergent-radius list budget. -/
theorem paper_block_uniform_divergent_radius_of_integer_source
    (θ : ℝ) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1) (half : Bool)
    (C : ℝ) (hC : 0 ≤ C) (R : ℝ → ℕ)
    (hR : Tendsto (fun L : ℝ => (R L:ℝ)/L) atTop atTop)
    (hcap : ∀ᶠ L : ℝ in atTop, (R L:ℝ) ≤ L^2)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < 2*θ-8/7 →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k))
 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      (∀ a ∈ H, a ≠ 0 ∧ a.natAbs ≤ R L) →
      ((H.card:ℝ) ≤ C*L / Real.log (Real.log ((R L:ℝ)/L))) →
      let X := paperBlockStart half θ L
      let Y := paperBlockLength half θ L
      let P := primesInBlock X Y
      δ ≤ ((P \ coveredPrimes X Y H).card:ℝ)/P.card := by
  obtain ⟨A,hA,hweight⟩ := radius_dependent_weight_budget_eventually C hC R hR
  let C0 : ℝ := 4*A*(6*C+2)+1
  let D : ℝ → ℤ := fun L => (R L:ℤ)
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  have hD : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 := by
    filter_upwards [hcap,hR.eventually_ge_atTop 1,eventually_ge_atTop (1:ℝ)] with L hc hr hL
    have hr' : L ≤ (R L:ℝ) := (one_le_div (by linarith)).mp hr
    have hrpos : 1 ≤ R L := by
      have hh : (1:ℝ) ≤ R L := by linarith
      exact_mod_cast hh
    refine ⟨by linarith,?_,hc⟩
    change (1:ℤ) ≤ (R L:ℤ)
    exact_mod_cast hrpos
  obtain ⟨δ,hδ,hout⟩ := paper_block_uniform_obstruction_prepared_of_integer_source θ hθlow hθ half C0 hC0 D hD hsource
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hweight,hout,eventually_ge_atTop (1:ℝ)] with L hw ho hL H hH hb
  apply ho H
  · intro a ha
    refine ⟨(hH a ha).1,?_⟩
    change |a| ≤ (R L:ℤ)
    rw [← Int.natCast_natAbs]
    exact_mod_cast (hH a ha).2
  · have hh := hw (smallRadiusCutoff L) H hH hb
    have hc : A*(6*C+2)*L ≤ C0*L/4 := by dsimp [C0]; nlinarith
    exact hh.trans hc

#print axioms paper_block_uniform_bounded_radius_of_integer_source
#print axioms paper_block_uniform_divergent_radius_of_integer_source
end PrimeShifts
