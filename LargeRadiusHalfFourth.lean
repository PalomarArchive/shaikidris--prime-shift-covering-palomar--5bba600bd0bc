module
public import LargeRadiusRightHalfTargets
public import MomentFourthRoundedGeometry
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The four-block divisor cutoff fits inside the rounded right half. -/
theorem right_half_four_interval_geometry (ρ σ θ : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hστ : σ < θ) (hθ : θ ≤ 1) :
    ∀ᶠ L : ℝ in atTop,
      let N := ⌈Real.exp (ρ*L)⌉₊
      let X := rightHalfStart θ L
      let Y := rightHalfLength θ L
      Real.exp (ρ*L) ≤ (N:ℝ) ∧ 2 ≤ N^4 ∧
      1 ≤ Real.log (((N^4:ℕ):ℝ)) ∧ 1 ≤ 2*L ∧
      Real.log (((N^4:ℕ):ℝ)) ≤ 2*L ∧ Real.log (X+Y) ≤ 2*L ∧ N^4 ≤ Y ∧
      Real.exp L ≤ (X:ℝ) ∧ Y ≤ X := by
  let τ : ℝ := (σ+θ)/2
  have hσ : 0 < σ := by linarith
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hστ' : σ < τ := by dsimp [τ]; linarith
  have hτθ : τ < θ := by dsimp [τ]; linarith
  have hτ1 : τ ≤ 1 := by linarith
  have hgeom := rounded_right_half_geometry σ θ τ hθ hτ hτθ (fun _ => 0) (by filter_upwards [] with L; simpa using (Real.exp_pos (σ*L)).le)
  have hexp : Tendsto (fun L : ℝ => Real.exp (θ*L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos (by linarith : 0 < θ)).mpr tendsto_id)
  filter_upwards [rounded_four_interval_geometry ρ σ τ hρ hgap hστ' hτ1,
    hgeom,hexp.eventually_ge_atTop 4,eventually_ge_atTop (1:ℝ)] with L hn hg he hL
  let N := ⌈Real.exp (ρ*L)⌉₊
  let X := rightHalfStart θ L
  let Y := rightHalfLength θ L
  obtain ⟨hN,hN2,hlogN,hL2,hlogup,_,hNY⟩ := hn
  have hfloor : ((⌊Real.exp (τ*L)⌋₊:ℕ):ℝ) ≤ Real.exp (τ*L) := Nat.floor_le (Real.exp_pos _).le
  have hNhalf : N^4 ≤ Y := by
    have hh : (((N^4:ℕ):ℝ)) ≤ (Y:ℝ) := by exact le_trans (by exact_mod_cast hNY) (hfloor.trans hg.2.2.2)
    exact_mod_cast hh
  have hXlow : Real.exp L ≤ (X:ℝ) := by
    have hh := Nat.lt_floor_add_one (Real.exp L + Real.exp (θ*L)/2)
    dsimp [X,rightHalfStart]
    linarith
  have hYX : Y ≤ X := by
    have heL := Real.exp_pos L
    have htop : (X:ℝ)+(Y:ℝ) ≤ 2*Real.exp L := hg.2.2.1
    have hh : (Y:ℝ) ≤ X := by linarith
    exact_mod_cast hh
  have hXpos : (0:ℝ) < X := (Real.exp_pos L).trans_le hXlow
  have htoppos : (0:ℝ) < (X:ℝ)+(Y:ℝ) := by positivity
  have hlogtop : Real.log (X+Y) ≤ 2*L := by
    have hh := Real.log_le_log htoppos hg.2.2.1
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.exp_ne_zero _),Real.log_exp] at hh
    have hlog2 : Real.log (2:ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    push_cast
    linarith
  exact ⟨hN,hN2,hlogN,hL2,hlogup,hlogtop,hNhalf,hXlow,hYX⟩

/-- Fourth-moment bound on the right half under the stated progression savings. -/
theorem right_half_fourth_moment_radius_budget
    (M : ℕ) (w χ : ℝ → ℝ) (ρ σ θ B : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hστ : σ < θ) (hθ : θ ≤ 1) (hB : 0 ≤ B)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hD : ∀ᶠ L : ℝ in atTop, L^2 ≤ (D L:ℝ))
    (hbudget : ∀ᶠ L : ℝ in atTop,
      ((J L).card:ℝ) ≤ B*L / Real.log (Real.log ((D L:ℝ)/L)))
    (hshifts : ∀ᶠ L : ℝ in atTop,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D L ∧ (∀ a ∈ J L, |a| ≤ D L) ∧ (D L:ℝ) ≤ Real.exp L)
    (hBV : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      let N := ⌈Real.exp (ρ*L)⌉₊
      let X := rightHalfStart θ L
      let Y := rightHalfLength θ L
      let P := (Finset.Ioc X (X+Y)).filter Nat.Prime
      (∑ q ∈ squarefreeCorrelationModuli (N^4), maxReducedProgressionError P Y q) ≤
        C * ((Y:ℝ) / L^T)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop,
      let X := rightHalfStart θ L
      let Y := rightHalfLength θ L
      let P := (Finset.Ioc X (X+Y)).filter Nat.Prime
      |(∑ n ∈ P, Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^4) / (Y:ℝ)| ≤ H := by
  let N : ℝ → ℕ := fun L => ⌈Real.exp (ρ*L)⌉₊
  let X : ℝ → ℕ := fun L => rightHalfStart θ L
  let Y : ℝ → ℕ := fun L => rightHalfLength θ L
  let P : ℝ → Finset ℕ := fun L => (Finset.Ioc (X L) (X L+Y L)).filter Nat.Prime
  have hθpos : 0 < θ := by linarith
  apply normalized_fourth_moment_radius_budget M w χ ρ B hρ hB hw hwcompact hχ hcut J D N X Y P hD hbudget ?_ hBV
  filter_upwards [hshifts, right_half_four_interval_geometry ρ σ θ hρ hgap hστ hθ,
    eventually_gt_atTop (0:ℝ)] with L hs hg hL
  obtain ⟨hnz,hDpos,hsh,hDexp⟩ := hs
  obtain ⟨hN,hN2,hlogN,hL2,hlogz,htop,hNY,hXlow,hYX⟩ := hg
  have hp : ∀ p ∈ P L, p.Prime ∧ X L ≤ p ∧ p ≤ X L+Y L ∧ (N L)^4 < p := by
    intro p hp
    obtain ⟨hi,hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hXp,hpend⟩ := Finset.mem_Ioc.mp hi
    exact ⟨hprime,hXp.le,hpend,lt_of_le_of_lt (hNY.trans hYX) hXp⟩
  have htarget : ∀ n ∈ P L, ∀ a ∈ J L, (n:ℤ)+a ≠ 0 := by
    intro n hn a ha
    have hnX : X L < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    have hDX : (D L:ℝ) ≤ X L := hDexp.trans hXlow
    have hDn : D L < (n:ℤ) := by
      have hh : (D L:ℝ) < n := lt_of_le_of_lt hDX (by exact_mod_cast hnX)
      exact_mod_cast hh
    have ha := (abs_le.mp (hsh a ha)).1
    omega
  exact ⟨hnz,hDpos,hsh,hDexp,hL,hN,hN2,hlogN,hL2,hlogz,htop,hNY,hp,htarget⟩

#print axioms right_half_fourth_moment_radius_budget
#print axioms right_half_four_interval_geometry
end PrimeShifts
