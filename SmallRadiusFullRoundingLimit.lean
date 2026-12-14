module
public import SmallRadiusFullRoundingCost
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- A real full-block discrepancy saving transfers to the rounded full
block, charging all boundary weights and modulus scans. -/
theorem rounded_full_mangoldt_saving_of_real
    (σ σ₁ θ τ : ℝ) (hσ : 0 < σ) (hσσ : σ < σ₁)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1) (hmargin : σ₁ < τ) (k : ℕ)
    (hReal : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ*L)⌉₊),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
          Real.exp (θ*L)) * L^k) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ*L)⌉₊),
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) /
          (roundedFullY θ L:ℝ)) * L^k) atTop (𝓝 0) := by
  have hθpos : 0 < θ := lt_trans hτ hτθ
  have hexp : Tendsto (fun L : ℝ => Real.exp (θ*L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hθpos).mpr tendsto_id)
  have hgeom := rounded_full_block_transfer_geometry_le_one σ σ₁ θ τ hσ hσσ hτ hτθ hθ
  have hcost := rounded_full_modulus_cost_tendsto_zero σ σ₁ θ τ hσ hσσ hτ hτθ hθ hmargin (k+1)
  have hupper := (hReal.const_mul 2).add (hcost.const_mul 13)
  simp only [mul_zero, zero_add] at hupper
  apply squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    apply mul_nonneg
    · apply div_nonneg ?_ (by positivity)
      exact Finset.sum_nonneg (fun q hq => max_mangoldt_block_error_nonneg _ _ _)
    · exact pow_nonneg hL _
  · filter_upwards [hgeom,hexp.eventually_ge_atTop 2,
      rounded_full_boundary_weight_linear θ hθ,eventually_ge_atTop (1:ℝ)] with L hg he hweight hL
    let N : ℕ := ⌈Real.exp (σ*L)⌉₊
    let Y : ℝ := roundedFullY θ L
    let S : ℝ := ∑ q ∈ squarefreeCorrelationModuli N,
      maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q
    let C : ℝ := 4 * Real.log ((max (roundedFullX L + roundedFullY θ L)
        ⌊Real.exp L + Real.exp (θ*L)⌋₊ : ℕ) + 1) + 1
    have hS : 0 ≤ S := Finset.sum_nonneg (fun q hq => max_mangoldt_block_error_nonneg _ _ _)
    have hY : 0 < Y := (Real.exp_pos _).trans_le hg.2.2.2
    have hreal : 0 < Real.exp (θ*L) := Real.exp_pos _
    have hcompare : Real.exp (θ*L)/2 ≤ Y := by
      have hfloor := Nat.lt_floor_add_one (Real.exp (θ*L))
      dsimp [Y,roundedFullY]
      linarith
    have hrat : S/Y ≤ 2*(S/Real.exp (θ*L)) := by
      have hh := div_le_div_of_nonneg_left hS (by positivity : 0 < Real.exp (θ*L)/2) hcompare
      convert hh using 1; ring
    have hcard : ((squarefreeCorrelationModuli N).card:ℝ) ≤ N := by
      exact_mod_cast squarefree_correlation_moduli_card_le N
    have hC : 0 ≤ C := by
      dsimp [C]
      have hlog : 0 ≤ Real.log ((max (roundedFullX L + roundedFullY θ L)
          ⌊Real.exp L + Real.exp (θ*L)⌋₊ : ℕ) + 1) := Real.log_nonneg (by
            have hh : (0:ℝ) ≤ (max (roundedFullX L + roundedFullY θ L) ⌊Real.exp L + Real.exp (θ*L)⌋₊ : ℕ) := by positivity
            linarith)
      linarith
    have hbound := rounded_full_mangoldt_sum_le_real θ L N
    have hsum : (∑ q ∈ squarefreeCorrelationModuli N,
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) ≤ S + (N:ℝ)*(13*L) := by
      have hh := mul_le_mul hcard (show C ≤ 13*L by exact hweight) hC (by positivity : (0:ℝ) ≤ N)
      dsimp [S,C] at *
      linarith
    have hnorm := div_le_div_of_nonneg_right hsum hY.le
    have hnorm' : (∑ q ∈ squarefreeCorrelationModuli N,
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) / Y ≤
        2*(S/Real.exp (θ*L)) + 13*((N:ℝ)/Y)*L := by
      rw [add_div] at hnorm
      have heq : ((N:ℝ)*(13*L))/Y = 13*((N:ℝ)/Y)*L := by ring
      rw [heq] at hnorm
      linarith
    have hh := mul_le_mul_of_nonneg_right hnorm' (pow_nonneg (by linarith : 0 ≤ L) k)
    dsimp [S,N,Y] at hh
    convert hh using 1 <;> simp only [pow_succ] <;> ring

#print axioms rounded_full_mangoldt_saving_of_real
end PrimeShifts
