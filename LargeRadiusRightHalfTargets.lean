module
public import SmallRadiusTargetCutoff
public import ProgressionHalfIdentity
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- On the right half, every shift of radius at most exp L has a positive
target above the divisor level, even when it points outside the block. -/
theorem right_half_targets_above_divisor_level (ρ θ : ℝ)
    (hρ : 0 < ρ) (hρθ : ρ < θ) :
    ∀ᶠ L : ℝ in atTop, ∀ (D : ℤ) (H : Finset ℤ),
      (D:ℝ) ≤ Real.exp L → (∀ a ∈ H, |a| ≤ D) →
      ∀ n ∈ primesInBlock (rightHalfStart θ L:ℝ) (rightHalfLength θ L:ℝ),
      ∀ a ∈ H,
        let N := ⌈Real.exp (ρ*L)⌉₊
        (n:ℤ)+a = ((((n:ℤ)+a).toNat:ℕ):ℤ) ∧ N < ((n:ℤ)+a).toNat := by
  have hδ : 0 < θ-ρ := by linarith
  have hexp : Tendsto (fun L : ℝ => Real.exp ((θ-ρ)*L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hδ).mpr tendsto_id)
  filter_upwards [hexp.eventually_ge_atTop 8,eventually_ge_atTop (1:ℝ)] with L hmargin hL
  intro D H hD hH n hn a ha
  let N : ℕ := ⌈Real.exp (ρ*L)⌉₊
  have hNhi : (N:ℝ) ≤ Real.exp (ρ*L)+1 := (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have hρexp : 1 ≤ Real.exp (ρ*L) := by
    simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ ρ*L by positivity)
  have hN2 : (N:ℝ) ≤ 2*Real.exp (ρ*L) := by linarith
  have hfactor : 8*Real.exp (ρ*L) ≤ Real.exp (θ*L) := by
    have hh := mul_le_mul_of_nonneg_left hmargin (Real.exp_pos (ρ*L)).le
    have hid : Real.exp (ρ*L)*Real.exp ((θ-ρ)*L) = Real.exp (θ*L) := by
      rw [← Real.exp_add]
      congr 1
      ring
    nlinarith [hid]
  have hn' := hn
  simp only [primesInBlock,Finset.mem_filter,Finset.mem_Ioc, Nat.floor_natCast] at hn'
  have hnlow : (rightHalfStart θ L:ℝ) + 1 ≤ n := by exact_mod_cast hn'.1.1
  have hfloor := Nat.lt_floor_add_one (Real.exp L + Real.exp (θ*L)/2)
  have hnreal : Real.exp L + Real.exp (θ*L)/2 < n := by
    dsimp [rightHalfStart] at hnlow
    linarith
  have hnN : (N:ℝ)+(D:ℝ) < n := by nlinarith [Real.exp_pos (ρ*L)]
  have hnint : (N:ℤ)+D < (n:ℤ) := by exact_mod_cast hnN
  have halo := (abs_le.mp (hH a ha)).1
  have htarget : (N:ℤ) < (n:ℤ)+a := by omega
  have hnonneg : (0:ℤ) ≤ (n:ℤ)+a := by omega
  have hcast := Int.toNat_of_nonneg hnonneg
  refine ⟨hcast.symm,?_⟩
  have : (N:ℤ) < ((((n:ℤ)+a).toNat:ℕ):ℤ) := by simpa [hcast] using htarget
  exact_mod_cast this

/-- The same target guarantee holds on the manuscript's real right half,
whose prime source set agrees exactly with the rounded one. -/
theorem real_right_half_targets_above_divisor_level (ρ θ : ℝ)
    (hρ : 0 < ρ) (hρθ : ρ < θ) :
    ∀ᶠ L : ℝ in atTop, ∀ (D : ℤ) (H : Finset ℤ),
      (D:ℝ) ≤ Real.exp L → (∀ a ∈ H, |a| ≤ D) →
      ∀ n ∈ primesInBlock (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2),
      ∀ a ∈ H,
        let N := ⌈Real.exp (ρ*L)⌉₊
        (n:ℤ)+a = ((((n:ℤ)+a).toNat:ℕ):ℤ) ∧ N < ((n:ℤ)+a).toNat := by
  filter_upwards [right_half_targets_above_divisor_level ρ θ hρ hρθ] with L h D H hD hH n hn a ha
  apply h D H hD hH n ?_ a ha
  rw [right_half_rounded_primes_eq]
  exact hn

#print axioms real_right_half_targets_above_divisor_level
#print axioms right_half_targets_above_divisor_level
end PrimeShifts
