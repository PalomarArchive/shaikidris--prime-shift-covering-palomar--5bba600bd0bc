module
public import LargeRadiusHalfMissedFraction
public import MomentPreparedData
public import MomentSmoothMarker
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The large-radius right-half missed-fraction obstruction with the
smooth tests and cancellation parameters constructed from the budget. -/
theorem right_half_missed_fraction_prepared
    (ρ σ θ τ B : ℝ) (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ)
    (hθ : θ ≤ 1) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ+1/2 < τ) (hB : 0 ≤ B)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hD : ∀ᶠ L : ℝ in atTop, L^2 ≤ (D L:ℝ))
    (hbudget : ∀ᶠ L : ℝ in atTop, ((J L).card:ℝ) ≤ B*L / Real.log (Real.log ((D L:ℝ)/L)))
    (hshifts : ∀ᶠ L : ℝ in atTop,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D L ∧ (∀ a ∈ J L, |a| ≤ D L) ∧ (D L:ℝ) ≤ Real.exp L)
    (hReal2 : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (ρ*L)⌉₊ * ⌈Real.exp (ρ*L)⌉₊),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0))
    (hReal4 : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop,
      δ ≤ (((primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)) \
        coveredPrimes (rightHalfStart θ L) (rightHalfLength θ L) (J L)).card:ℝ) /
          (primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)).card := by
  obtain ⟨C,hC,hsize⟩ := fourth_radius_shift_budgets D J B hB hD hbudget
  let Λ : ℝ := 4*C+1
  let β : ℝ := ρ/2
  have hΛ : 0 < Λ := by dsimp [Λ]; linarith
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβρ : β < ρ := by dsimp [β]; linarith
  have hcbudget : 4*C ≤ Λ := by dsimp [Λ]; linarith
  obtain ⟨G,hG,hGc,hG0,hGs,_,_⟩ := exists_smooth_prime_marker ρ hρ
  obtain ⟨g,χ,Lip,M,hgs,hgc,hg,hgv,hmass,hsquare,hgmoment,hχ,hχc,hχbound,hone,hcut,hLip,hlip,hM,hcoeff⟩ :=
    exists_prepared_cancellation_data Λ β ρ C G hΛ hβ hβρ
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
  have hclass : ∀ᶠ L : ℝ in atTop, 0 < L ∧ (J L).card *
      ((∏ p ∈ primeCutoff ⌊Real.log (D L:ℝ)/4⌋₊, (p:ℝ) / ((p:ℝ)-1)) / L) ≤ C := by
    filter_upwards [hsize,eventually_gt_atTop (0:ℝ)] with L hs hL
    exact ⟨hL,hs.1⟩
  exact right_half_missed_fraction_of_real_mangoldt M w χ G g ρ (r/(M:ℝ)) σ θ τ B β Λ C Lip
    hM hρ hr' hβ hΛ hgap hθ hτ hτθ hmargin hB hC hLip hcbudget hw hwc hχ hcut
    hχbound hone hvanish hG hGc hGs hG0 hg hgs hgc ⟨r,hr,hzero⟩ (fun u hu => hzero u (by linarith))
    hmass hsquare hgmoment hlip rfl hcoeff.le J D hD hbudget hshifts hclass hReal2 hReal4

#print axioms right_half_missed_fraction_prepared
end PrimeShifts
