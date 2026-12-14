module
public import DistributionBlockGeometry
@[expose] public section
namespace PrimeShifts
open Filter
open scoped Topology

/-- Rounding the common source scale down to an integer preserves both
allowed starts and lengths, and the factor-two normalizations. -/
theorem integer_source_full_half_geometry (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∀ᶠ L : ℝ in atTop,
      let X := Real.exp L
      let Y := Real.exp (θ*L)
      let T : ℝ := ⌊2*X⌋₊
      let H := T^θ
      T/2 ≤ X ∧ X ≤ T ∧ T/2 ≤ X+Y/2 ∧ X+Y/2 ≤ T ∧
      0 < Y/2 ∧ Y/2 ≤ Y ∧ Y ≤ H ∧ H ≤ 2*Y ∧
      L ≤ Real.log T ∧ Real.log T ≤ 2*L := by
  filter_upwards [full_half_source_geometry θ hθ hθ1,eventually_ge_atTop (1:ℝ)] with L hgeom hL
  let X := Real.exp L
  let Y := Real.exp (θ*L)
  let T : ℝ := ⌊2*X⌋₊
  let H := T^θ
  have hX : 0 < X := Real.exp_pos _
  have hX2 : (2:ℝ) ≤ X := by linarith [Real.add_one_le_exp L]
  have hY : 0 < Y := Real.exp_pos _
  have hYX : Y ≤ X := Real.exp_le_exp.mpr (by nlinarith)
  have hTupper : T ≤ 2*X := Nat.floor_le (by positivity)
  have hTlower : 2*X < T+1 := Nat.lt_floor_add_one (2*X)
  have hTX : X ≤ T := by linarith
  have hTpos : 0 < T := lt_of_lt_of_le hX hTX
  have hloglo : L ≤ Real.log T := by
    have hh := Real.log_le_log hX hTX
    simpa only [X,Real.log_exp] using hh
  have hloghi : Real.log T ≤ 2*L := by
    have hh := Real.log_le_log hTpos hTupper
    exact hh.trans hgeom.2.2.2.2.2.2.2.2.2
  have hHlo : Y ≤ H := by
    rw [show H = T^θ by rfl, Real.rpow_def_of_pos hTpos]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hHhi : H ≤ 2*Y := by
    have hh : H ≤ (2*X)^θ := Real.rpow_le_rpow hTpos.le hTupper hθ.le
    exact hh.trans hgeom.2.2.2.2.2.2.2.1
  dsimp only [X,Y,T,H] at *
  refine ⟨by linarith,by linarith,by linarith,by linarith,by positivity,by linarith,
    hHlo,hHhi,hloglo,hloghi⟩

#print axioms integer_source_full_half_geometry
end PrimeShifts
