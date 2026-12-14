module
public import PaperBlockCoverage
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped Topology

/-- The selected-class moment bounds and modulus-one saving give a positive
missed-prime fraction on either exact real paper block. -/
theorem paper_block_selected_moment_obstruction (θ : ℝ) (hθ : θ ≤ 1) (half : Bool) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : Finset ℤ) (D : ℤ) (C0 : ℝ)
      (M : ℕ) (w χ : ℝ → ℝ) (a b : ℝ),
      let X := paperBlockStart half θ L
      let Y := paperBlockLength half θ L
      let P := primesInBlock X Y
      let C := selectedShiftClasses H L C0
      let W := primorial (smallRadiusCutoff L)
      let J := fun c => H.filter (shiftGoodInClass W c)
      let z := fun c n => fullSimplexDivisorWeight n M w χ L (J c)
      let hits := fun c n => ((J c).filter (fun h => ((n:ℤ)+h).toNat.Prime)).card
      (D:ℝ) ≤ L^2 → (∀ h ∈ H, |h| ≤ D) → 0 < C0 →
      0 ≤ a → 0 < b →
      (∑ h ∈ H, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C0*L/4 →
      (∑ q ∈ squarefreeCorrelationModuli 1, maxReducedProgressionError P Y q) ≤ Y →
      (∀ c ∈ C, a/(Nat.totient W:ℝ) ≤
        (∑ n ∈ P.filter (fun n => n%W=c), (Real.log n/Y)*(z c n)^2) -
        (∑ n ∈ P.filter (fun n => n%W=c), (Real.log n/Y)*(hits c n:ℝ)*(z c n)^2)) →
      (∀ c ∈ C, (∑ n ∈ P.filter (fun n => n%W=c), (Real.log n/Y)*(z c n)^4) ≤
        b/(Nat.totient W:ℝ)) →
      a^2/b/8 ≤ ((P \ coveredPrimes X Y H).card:ℝ)/P.card := by
  filter_upwards [paper_block_actual_moment_obstruction θ half,
    smallRadiusCutoff_tendsto.eventually_ge_atTop 2,
    eventually_ge_atTop (2:ℝ)] with L hobs hK hL
  intro H D C0 M w χ a b
  dsimp only
  intro hD hshift hC ha hb hweight hsave hgap hfourth
  let X := paperBlockStart half θ L
  let Y := paperBlockLength half θ L
  have hex : (2:ℝ) ≤ Real.exp L := by
    have hh := Real.add_one_le_exp L
    linarith
  have hexp : Real.exp (θ*L) ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith)
  have hX : 2 ≤ X := by dsimp [X]; cases half <;> simp [paperBlockStart] <;> linarith [Real.exp_pos (θ*L)]
  have hY : 0 < Y := by dsimp [Y]; cases half <;> simp [paperBlockLength] <;> positivity
  have hYX : Y ≤ X := by
    cases half with
    | false =>
      change Real.exp (θ*L) ≤ Real.exp L
      exact hexp
    | true =>
      change Real.exp (θ*L)/2 ≤ Real.exp L + Real.exp (θ*L)/2
      have := Real.exp_pos L
      linarith
  have hsize := selected_half_of_truncated_weight_sum H L C0 (by linarith) hC hK hweight
  rw [reducedShiftClasses_card] at hsize
  have hatom := prime_block_atom_bound_of_progression_sum X Y 1 1 0 hX hY hYX (by norm_num) (by norm_num) (by simpa using hsave)
  have result := hobs H D (selectedShiftClasses H L C0) M w χ a b 4
    hD hshift hY ha hb (by norm_num) hsize hatom hgap hfourth
  norm_num at result ⊢
  exact result

#print axioms paper_block_selected_moment_obstruction
end PrimeShifts
