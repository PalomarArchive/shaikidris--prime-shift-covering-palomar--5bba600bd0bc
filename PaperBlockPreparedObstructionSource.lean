module
public import PaperBlockUniformObstructionSource
public import MomentPreparedData
public import MomentSmoothMarker
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Uniform paper-block obstruction with the test functions constructed,
conditional only on the source-window estimate and explicit shift budgets. -/
theorem paper_block_uniform_obstruction_prepared_of_integer_source
    (θ : ℝ) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1) (half : Bool)
    (C0 : ℝ) (hC0 : 0 < C0) (D : ℝ → ℤ)
    (hD : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2)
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
      (∑ h ∈ H, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C0*L/4 →
      let X := paperBlockStart half θ L
      let Y := paperBlockLength half θ L
      let P := primesInBlock X Y
      δ ≤ ((P \ coveredPrimes X Y H).card:ℝ)/P.card := by
  let d : ℝ := min (2*θ-8/7) (θ-1/2)
  have hd : 0 < d := by dsimp [d]; apply lt_min <;> linarith
  have hd1 : d ≤ 2*θ-8/7 := min_le_left _ _
  have hd2 : d ≤ θ-1/2 := min_le_right _ _
  let η : ℝ := d/8
  have hη : 0 < η := by dsimp [η]; linarith
  have hlevel : (η+η)+(η+η) < 2*θ-8/7 := by dsimp [η]; linarith
  have hwindow : (η+η)+(η+η)+1/2 < θ := by dsimp [η]; linarith
  let Λ : ℝ := 4*C0+1
  let β : ℝ := η/2
  have hΛ : 0 < Λ := by dsimp [Λ]; linarith
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβη : β < η := by dsimp [β]; linarith
  have hbudget : 4*C0 ≤ Λ := by dsimp [Λ]; linarith
  obtain ⟨G,hG,hGc,hG0,hGs,_,_⟩ := exists_smooth_prime_marker η hη
  obtain ⟨g,χ,B,M,hgs,hgc,hg,hgv,hmass,hsquare,hgmoment,hχ,hχc,hχbound,hone,hcut,hB,hlip,hM,hcoeff⟩ :=
    exists_prepared_cancellation_data Λ β η C0 G hΛ hβ hβη
  let w : ℝ → ℝ := fun u => (M:ℝ)/Real.sqrt Λ*g ((M:ℝ)*u)
  have hMpos : (0:ℝ) < M := by exact_mod_cast hM
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul (hgs.comp (contDiff_const.mul contDiff_id))
  have hwc : HasCompactSupport w := by
    have hsc : HasCompactSupport (fun u : ℝ => g ((M:ℝ)*u)) := by
      simpa only [smul_eq_mul] using hgc.comp_smul (ne_of_gt hMpos)
    exact hsc.mul_left
  obtain ⟨r,hr,hzero⟩ := hgv
  have hr' : 0 < r/(M:ℝ) := div_pos hr hMpos
  have hvanish : ∀ x, x < r/(M:ℝ) → w x = 0 := by
    intro x hx
    have hx' : (M:ℝ)*x < r := by
      have hh := (lt_div_iff₀ hMpos).mp hx
      nlinarith
    simp [w,hzero _ hx']
  exact paper_block_uniform_missed_fraction_of_integer_source θ hθlow hθ M w χ G half η (r/(M:ℝ))
    hη hr' hlevel hwindow hw hwc hχ hcut hvanish g β Λ hM hβ hΛ hgs hgc ⟨r,hr,hzero⟩
    hmass hsquare hgmoment hχbound hone rfl C0 B hB hbudget hg (fun u hu => hzero u (by linarith))
    hlip hG0 hG hGc hGs hcoeff.le D hC0 hD hsource

#print axioms paper_block_uniform_obstruction_prepared_of_integer_source
end PrimeShifts
