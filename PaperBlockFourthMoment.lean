module
public import PaperBlockMixedMoment
public import ConditionedRealUniformFourth
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Uniform selected-class fourth moment on either exact paper block, under
all-powers prime-progression savings. -/
theorem paper_block_uniform_fourth_of_prime_savings
    (M : ℕ) (w χ : ℝ → ℝ) (η σ α κ θ τ C0 : ℝ)
    (hη : 0 < η) (hgap : (η+η)+(η+η) < σ)
    (hσα : σ < α) (hα : 0 < α) (hακ : α < κ) (hτ : 0 < τ)
    (hτθ : τ < θ) (hθ : θ ≤ 1) (hmargin : κ+1/2 < τ) (hC0 : 0 < C0)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, η ≤ |x| → χ x = 0)
    (half : Bool) (H : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L)
    (hweights : ∀ᶠ L : ℝ in atTop,
      (∑ h ∈ H L, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C0*L/4)
    (hBV : ∀ T : ℕ, ∃ A : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff α L),
        maxReducedProgressionError (primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L))
          (paperBlockLength half θ L) q) ≤ A * (paperBlockLength half θ L / L^T)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop, ∀ b ∈ selectedShiftClasses (H L) L C0,
      let W := primorial (smallRadiusCutoff L)
      let J := (H L).filter (shiftGoodInClass W b)
      let P := primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L)
      let Y := paperBlockLength half θ L
      |(∑ n ∈ P.filter (fun n => n % W = b),
        Real.log n * (fullSimplexDivisorWeight n M w χ L J)^4) /
          (Y/(Nat.totient W:ℝ))| ≤ A := by
  classical
  let J : ℝ → ℕ → Finset ℤ := fun L b => (H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) b)
  let C : ℝ → Finset ℕ := fun L => selectedShiftClasses (H L) L C0
  let N : ℝ → ℕ := fun L => ⌈Real.exp (η*L)⌉₊
  let X : ℝ → ℝ := paperBlockStart half θ
  let Y : ℝ → ℝ := paperBlockLength half θ
  let P : ℝ → Finset ℕ := fun L => primesInBlock (X L) (Y L)
  let K : ℝ → ℕ := paperCorrelationCutoff α
  have hselected : ∀ᶠ L : ℝ in atTop, (C L).Nonempty := by
    filter_upwards [hstruct,hweights,smallRadiusCutoff_tendsto.eventually_ge_atTop 2] with L hs hw' hK
    have hhalf := selected_half_of_truncated_weight_sum (H L) L C0 hs.1 hC0 hK hw'
    have hpos : (0:ℝ) < (reducedShiftClasses (primorial (smallRadiusCutoff L))).card := by
      rw [reducedShiftClasses_card]
      exact_mod_cast Nat.totient_pos.mpr (primorial_pos _)
    apply Finset.card_pos.mp
    have hspos : (0:ℝ) < (selectedShiftClasses (H L) L C0).card := by linarith
    exact_mod_cast hspos
  have hη1 : η < 1 := by linarith
  have hσ1 : σ < 1 := by linarith
  have hmarker := paper_block_selected_marker_geometry η θ hη hη1 half (fun _ => 0) (by simp) H D C0 hstruct
  have hlevel := rounded_four_divisor_level_bounds η σ hη hgap
  have hprime := paper_block_fourth_cutoff_lt_source η σ θ hη hgap hσ1 half
  have hgeom := paper_block_mixed_global_geometry α κ θ τ hα hακ hτ hτθ hθ hmargin half
  have hstruct' : ∀ᶠ L : ℝ in atTop, ∀ b ∈ C L,
      1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ J L b, |a| ≤ D L := by
    filter_upwards [hstruct] with L h b hb
    exact ⟨h.2.1,h.2.2.1,fun a ha => (h.2.2.2 a (Finset.mem_filter.mp ha).1).2⟩
  have hNupper : ∀ᶠ L : ℝ in atTop, (((N L)^4:ℕ):ℝ) ≤ Real.exp (σ*L) := by
    filter_upwards [hlevel] with L h
    exact h.2.2
  have hsave := selected_fourth_savings_of_real_bigO σ α hσα J C D X Y N P hstruct' hNupper hgeom hBV
  have hdata : ∀ᶠ L : ℝ in atTop, ∀ b ∈ C L,
      let W := primorial (smallRadiusCutoff L)
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧
      (∀ a ∈ J L b, a ≠ 0 ∧ |a| ≤ D L) ∧
      Real.exp (η*L) ≤ N L ∧ Real.exp (((η+η)+(η+η))*L) ≤ (((N L)^4:ℕ):ℝ) ∧
      0 < Y L ∧ (∀ p ∈ P L, p.Prime ∧ (N L)^4 < p) ∧
      b < W ∧ b.Coprime W ∧ (∀ a ∈ J L b, shiftGoodInClass W b a) ∧
      (∀ n ∈ (P L).filter (fun n => n%W=b), ∀ a ∈ J L b, (n:ℤ)+a ≠ 0) ∧
      (J L b).card * (((W:ℝ)/(Nat.totient W:ℝ))/L) ≤ C0 := by
    filter_upwards [hstruct,hmarker,hlevel,hprime,hgeom] with L hs hm hl hp hg b hb
    have hsel : b < primorial (smallRadiusCutoff L) ∧ b.Coprime (primorial (smallRadiusCutoff L)) := by
      have hh := (Finset.mem_filter.mp hb).1
      simpa [C,selectedShiftClasses,reducedShiftClasses] using hh
    have hd := hm b hb
    rcases hd with ⟨hL,hNp,hY,hN,hG,hP,htarget,hsize⟩
    refine ⟨hL,hs.2.1,hs.2.2.1,?_,hN,hl.2.1,hY,?_,hsel.1,hsel.2,?_,?_,hsize⟩
    · intro a ha; exact hs.2.2.2 a (Finset.mem_filter.mp ha).1
    · intro p hp'; exact ⟨(hg.2.2.2.2.2.2.2.2 p hp').1,hp p hp'⟩
    · intro a ha; exact (Finset.mem_filter.mp ha).2
    · intro n hn a ha
      have hh := (htarget n hn a ha).2
      have hp : 0 < ((n:ℤ)+a).toNat := by omega
      intro hz
      simp [hz] at hp
  exact uniform_conditioned_fourth_of_unweighted_real_savings M w χ η C0 hη hC0.le hw hwcompact hχ hcut
    J C D N K X Y P (fun L => 2*L) (fun s => 3*s+3)
    ((tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<2)).mpr tendsto_id)
    hselected hdata (fun s hs => hsave s)

#print axioms paper_block_uniform_fourth_of_prime_savings
end PrimeShifts
