module
public import PaperIntegerGap
public import SmallRadiusTargetCutoff
public import MomentWeightedMarker
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- For either paper block, every quadratically bounded shift of a source
prime is a positive integer above the rounded divisor cutoff. -/
theorem paper_block_target_above_divisor_level (η θ : ℝ)
    (hη : 0 < η) (hη1 : η < 1) (half : Bool) :
    ∀ᶠ L : ℝ in atTop, ∀ (D : ℤ) (H : Finset ℤ),
      (D:ℝ) ≤ L^2 → (∀ a ∈ H, |a| ≤ D) →
      ∀ n ∈ primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L), ∀ a ∈ H,
        let N := ⌈Real.exp (η*L)⌉₊
        (n:ℤ)+a = ((((n:ℤ)+a).toNat:ℕ):ℤ) ∧ N < ((n:ℤ)+a).toNat := by
  have hδ : 0 < 1-η := by linarith
  have hexp : Tendsto (fun L : ℝ => Real.exp ((1-η)*L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hδ).mpr tendsto_id)
  filter_upwards [hexp.eventually_ge_atTop 4,
    (Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℝ)] with L hmargin hpoly hL
  intro D H hD hH n hn a ha
  let N : ℕ := ⌈Real.exp (η*L)⌉₊
  have hLpos : 0 < L := by linarith
  have hNhi : (N:ℝ) < Real.exp (η*L)+1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hηexp : 1 ≤ Real.exp (η*L) := by
    simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ η*L by positivity)
  have hN2 : (N:ℝ) < 2*Real.exp (η*L) := by linarith
  have hfactor : 4*Real.exp (η*L) ≤ Real.exp L := by
    have hh := mul_le_mul_of_nonneg_left hmargin (Real.exp_pos (η*L)).le
    have hid : Real.exp (η*L)*Real.exp ((1-η)*L) = Real.exp L := by
      rw [← Real.exp_add]
      congr 1
      ring
    nlinarith [hid]
  have hpoly' : 2*L^2 ≤ Real.exp L := (le_div_iff₀ (sq_pos_of_pos hLpos)).mp hpoly
  have hND : (N:ℝ)+(D:ℝ) < Real.exp L := by nlinarith [Real.exp_pos (η*L)]
  have hnlo : Real.exp L ≤ (n:ℝ) := by
    have hlo := (prime_in_real_block_bounds _ _ (by cases half <;> simp [paperBlockStart] <;> positivity)
      (by cases half <;> simp [paperBlockLength] <;> positivity) n hn).2.1
    cases half <;> simp only [paperBlockStart,Bool.false_eq_true,ite_false,ite_true] at hlo
    · exact hlo
    · have hp := Real.exp_pos (θ*L); linarith
  have hni : (N:ℤ)+D < (n:ℤ) := by exact_mod_cast hND.trans_le hnlo
  have halo := (abs_le.mp (hH a ha)).1
  have htarget : (N:ℤ) < (n:ℤ)+a := by omega
  have hnonneg : (0:ℤ) ≤ (n:ℤ)+a := by omega
  have hcast := Int.toNat_of_nonneg hnonneg
  refine ⟨hcast.symm,?_⟩
  have : (N:ℤ) < ((((n:ℤ)+a).toNat:ℕ):ℤ) := by simpa [hcast] using htarget
  exact_mod_cast this

/-- The marker geometry required by the gap theorem follows uniformly from
the selected-class condition and the quadratic shift radius. -/
theorem paper_block_selected_marker_geometry (η θ : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (half : Bool) (G : ℝ → ℝ) (hGs : ∀ x, η ≤ x → G x = 0)
    (H : ℝ → Finset ℤ) (D : ℝ → ℤ) (C0 : ℝ)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ (∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L)) :
    ∀ᶠ L : ℝ in atTop, ∀ c ∈ selectedShiftClasses (H L) L C0,
      let W := primorial (smallRadiusCutoff L)
      let J := (H L).filter (shiftGoodInClass W c)
      let P := primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L)
      let Y := paperBlockLength half θ L
      let N := ⌈Real.exp (η*L)⌉₊
      0 < L ∧ 1 ≤ N ∧ 0 < Y ∧ Real.exp (η*L) ≤ N ∧
      (∀ d : ℕ, N < d → G (Real.log d / L) = 0) ∧
      (∀ n ∈ P.filter (fun n => n % W = c), 1 ≤ n) ∧
      (∀ n ∈ P.filter (fun n => n % W = c), ∀ a ∈ J,
        (n:ℤ)+a = ((((n:ℤ)+a).toNat:ℕ):ℤ) ∧ N < ((n:ℤ)+a).toNat) ∧
      (J.card:ℝ) * (((W:ℝ)/(Nat.totient W:ℝ))/L) ≤ C0 := by
  classical
  filter_upwards [hstruct,paper_block_target_above_divisor_level η θ hη hη1 half] with L hs ht c hc
  let W := primorial (smallRadiusCutoff L)
  let J := (H L).filter (shiftGoodInClass W c)
  let N := ⌈Real.exp (η*L)⌉₊
  have hN : Real.exp (η*L) ≤ (N:ℝ) := Nat.le_ceil _
  have hNpos : 1 ≤ N := by
    have hn : (0:ℝ) < (N:ℝ) := (Real.exp_pos _).trans_le hN
    exact_mod_cast (show 0 < N by exact_mod_cast hn)
  have hY : 0 < paperBlockLength half θ L := by cases half <;> simp [paperBlockLength] <;> positivity
  have hstart : 0 ≤ paperBlockStart half θ L := by cases half <;> simp [paperBlockStart] <;> positivity
  refine ⟨hs.1,hNpos,hY,hN,marker_support_from_simplex N L η G hs.1 hN hGs,?_,?_,?_⟩
  · intro n hn
    exact (prime_in_real_block_bounds _ _ hstart hY.le n (Finset.mem_filter.mp hn).1).1.one_le
  · intro n hn a ha
    exact ht (D L) (H L) hs.2.2.1 (fun a ha => (hs.2.2.2 a ha).2)
      n (Finset.mem_filter.mp hn).1 a (Finset.mem_filter.mp ha).1
  · exact (Finset.mem_filter.mp hc).2

#print axioms paper_block_selected_marker_geometry

#print axioms paper_block_target_above_divisor_level
end PrimeShifts
