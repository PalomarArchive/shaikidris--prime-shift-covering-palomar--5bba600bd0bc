module
public import LargeRadiusHalfFourth
public import MomentRoundedHalfSecondTwoL
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The actual large-radius right half satisfies the second-moment data
with the safe 2L logarithmic envelope. -/
theorem right_half_second_moment_data_twoL
    (ρ σ θ B : ℝ) (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ)
    (hστ : σ < θ) (hθ : θ ≤ 1) (hB : 0 ≤ B)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hD : ∀ᶠ L : ℝ in atTop, L^2 ≤ (D L:ℝ))
    (hbudget : ∀ᶠ L : ℝ in atTop,
      ((J L).card:ℝ) ≤ B*L / Real.log (Real.log ((D L:ℝ)/L)))
    (hshifts : ∀ᶠ L : ℝ in atTop,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D L ∧ (∀ a ∈ J L, |a| ≤ D L) ∧ (D L:ℝ) ≤ Real.exp L) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      (∀ᶠ L : ℝ in atTop, D L < (rightHalfStart θ L:ℤ)) ∧
      (∀ᶠ L : ℝ in atTop,
        MomentIntervalInput ρ C₀ B L (J L) (D L) (⌈Real.exp (ρ*L)⌉₊)
          (rightHalfStart θ L) (rightHalfLength θ L)
          (primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)) (2*L)) := by
  obtain ⟨C₀,hC₀,hsize⟩ := fourth_radius_shift_budgets D J B hB hD hbudget
  refine ⟨C₀,hC₀,?_,?_⟩
  · have hexp : Tendsto (fun L : ℝ => Real.exp (θ*L)) atTop atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos (by linarith : 0 < θ)).mpr tendsto_id)
    filter_upwards [hshifts,hexp.eventually_ge_atTop 4] with L hs he
    have hfloor := Nat.lt_floor_add_one (Real.exp L + Real.exp (θ*L)/2)
    have hx : Real.exp L < (rightHalfStart θ L:ℝ) := by
      dsimp [rightHalfStart]
      linarith
    have hh : (D L:ℝ) < (rightHalfStart θ L:ℝ) := lt_of_le_of_lt hs.2.2.2 hx
    exact_mod_cast hh
  · have hr : 0 < ρ+ρ := by linarith
    filter_upwards [hD,hbudget,hshifts,hsize,
      right_half_four_interval_geometry ρ σ θ hρ hgap hστ hθ,
      rounded_divisor_level_bounds ρ σ hρ (by linarith),
      eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1/(ρ+ρ))] with L hd hb hs hz hg hn hL ht
    let N : ℕ := ⌈Real.exp (ρ*L)⌉₊
    let X : ℕ := rightHalfStart θ L
    let Y : ℕ := rightHalfLength θ L
    let P := primesInBlock (X:ℝ) (Y:ℝ)
    obtain ⟨hN,hN4,hlog4,hL2,hlog4up,htop,hN4Y,hXlow,hYX⟩ := hg
    obtain ⟨_,hN2low,_⟩ := hn
    have hρL : 1 ≤ (ρ+ρ)*L := by simpa only [mul_comm] using (div_le_iff₀ hr).mp ht
    have h2exp : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have hN2 : 2 ≤ N*N := by
      have hh : (2:ℝ) ≤ ((N*N:ℕ):ℝ) := h2exp.trans ((Real.exp_le_exp.mpr hρL).trans hN2low)
      exact_mod_cast hh
    have hN2pos : (0:ℝ) < ((N*N:ℕ):ℝ) := by exact_mod_cast (show 0 < N*N by omega)
    have hlog2 : 1 ≤ Real.log (((N*N:ℕ):ℝ)) := by
      have hh := Real.log_le_log (Real.exp_pos 1) ((Real.exp_le_exp.mpr hρL).trans hN2low)
      simpa using hh
    have hNge : 1 ≤ N := by nlinarith
    have hN24 : N*N ≤ N^4 := by
      have hh := pow_le_pow_right₀ hNge (show (2:ℕ) ≤ 4 by omega)
      simpa only [pow_two] using hh
    have hlog2up : Real.log (((N*N:ℕ):ℝ)) ≤ 2*L := by
      exact (Real.log_le_log hN2pos (by exact_mod_cast hN24)).trans hlog4up
    have hNY : N*N ≤ Y := hN24.trans hN4Y
    have hP : ∀ p ∈ P, p.Prime ∧ X ≤ p ∧ p ≤ X+Y ∧ N*N < p := by
      intro p hp
      simp only [P,primesInBlock, ← Nat.cast_add,Nat.floor_natCast,Finset.mem_filter,Finset.mem_Ioc] at hp
      exact ⟨hp.2,hp.1.1.le,hp.1.2,lt_of_le_of_lt (hNY.trans hYX) hp.1.1⟩
    refine ⟨hd,hz.2,hb,by linarith,hs.2.1,hs.2.2.2,hs.1,hs.2.2.1,
      (by simpa only [Nat.cast_mul] using hN2low),hN2,
      (by simpa only [Nat.cast_mul] using hlog2),by linarith,
      (by simpa only [Nat.cast_mul] using hlog2up),htop,hNY,hP⟩

#print axioms right_half_second_moment_data_twoL
end PrimeShifts
