module
public import PaperBlockPrimeSaving
public import SmallRadiusWeightProduct
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The actual marked mixed moment on either paper block, uniformly over the
selected classes, assuming all-powers prime-progression savings. -/
theorem paper_block_uniform_marked_moment_of_prime_savings
    (M : ℕ) (w χ G : ℝ → ℝ) (η r σ α κ θ τ C0 : ℝ)
    (hη : 0 < η) (hr : 0 < r) (hgap : (η+η)+(η+η) < σ)
    (hσα : σ < α) (hα : 0 < α) (hακ : α < κ) (hτ : 0 < τ)
    (hτθ : τ < θ) (hθ : θ ≤ 1) (hmargin : κ+1/2 < τ) (hC0 : 0 < C0)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, η ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, η ≤ x → G x = 0)
    (half : Bool) (H : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L)
    (hweights : ∀ᶠ L : ℝ in atTop,
      (∑ h ∈ H L, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C0*L/4)
    (hBV : ∀ T : ℕ, ∃ A : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff α L),
        maxReducedProgressionError (primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L))
          (paperBlockLength half θ L) q) ≤ A * (paperBlockLength half θ L / L^T)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ b ∈ selectedShiftClasses (H L) L C0,
      let W := primorial (smallRadiusCutoff L)
      let J := (H L).filter (shiftGoodInClass W b)
      let P := primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L)
      let Y := paperBlockLength half θ L
      let N := ⌈Real.exp (η*L)⌉₊
      |(∑ a ∈ J, (∑ n ∈ P.filter (fun n => n % W = b),
        Real.log n * ((fullPrimeMarker (((n:ℤ)+a).toNat) L G)^2 *
          (simplexDeletedWeight N n M w χ L J a)^2)) / (Y/(Nat.totient W:ℝ))) -
      ∑ j ∈ range (M+1), (j+1:ℝ)*((J.card.choose (j+1):ℕ):ℝ)*
        (((W:ℝ)/(Nat.totient W:ℝ))/L)^(j+1)*markedSquareCoefficient M j w χ G| < ε := by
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
  have hmarker := paper_block_selected_marker_geometry η θ hη hη1 half G hGs H D C0 hstruct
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
  have hbase : ∀ᶠ L : ℝ in atTop, ∀ b ∈ C L, 0 < L ∧ Real.exp (η*L) ≤ N L ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0) ∧
      (∀ a ∈ J L b, shiftGoodInClass (primorial (smallRadiusCutoff L)) b a ∧
        (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b),
          (n:ℤ)+a = ((((n:ℤ)+a).toNat:ℕ):ℤ)) ∧
        (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b),
          ((n:ℤ)+a).toNat ≠ 0)) := by
    filter_upwards [hmarker] with L hm b hb
    have hg := hm b hb
    rcases hg with ⟨hL,hN,hY,hNL,hG,hP,htarget,hsize⟩
    refine ⟨hL,hNL,hG,?_⟩
    intro a ha
    refine ⟨(Finset.mem_filter.mp ha).2,?_,?_⟩
    · intro n hn; exact (htarget n hn a ha).1
    · intro n hn; have hh := (htarget n hn a ha).2; omega
  have hdata : ∀ᶠ L : ℝ in atTop, ∀ b ∈ C L,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧
      (∀ a ∈ J L b, a ≠ 0 ∧ |a| ≤ D L) ∧
      Real.exp (((η+η)+(η+η))*L) ≤ (((N L)^4:ℕ):ℝ) ∧ 0 < Y L ∧
      (∀ p ∈ P L, p.Prime ∧ (N L)^4 < p) ∧
      b < primorial (smallRadiusCutoff L) ∧ b.Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L b).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C0 := by
    filter_upwards [hstruct,hmarker,hlevel,hprime,hgeom] with L hs hm hl hp hg b hb
    have hsel : b < primorial (smallRadiusCutoff L) ∧ b.Coprime (primorial (smallRadiusCutoff L)) := by
      have hh := (Finset.mem_filter.mp hb).1
      simpa [C,selectedShiftClasses,reducedShiftClasses] using hh
    have hd := hm b hb
    refine ⟨hs.1,hs.2.1,hs.2.2.1,?_,hl.2.1,hd.2.2.1,?_,hsel.1,hsel.2,hd.2.2.2.2.2.2.2⟩
    · intro a ha; exact hs.2.2.2 a (Finset.mem_filter.mp ha).1
    · intro p hp'
      exact ⟨(hg.2.2.2.2.2.2.2.2 p hp').1,hp p hp'⟩
  exact conditioned_marked_uniform_moment_of_unweighted_real_savings M w χ G η r C0 hη hr hC0.le
    hw hwcompact hχ hcut hvanish hG hGc hGs J C D N P Y (fun _ a n => ((n:ℤ)+a).toNat)
    X K (fun L => 2*L) (fun s => 3*s+3)
    ((tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<2)).mpr tendsto_id)
    hselected hbase hdata (fun s hs => hsave s)

#print axioms paper_block_uniform_marked_moment_of_prime_savings
end PrimeShifts
