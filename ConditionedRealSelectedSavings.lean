module
public import SmallRadiusFourthSaving
public import ConditionedMixedRealUniform
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- All-powers real-interval errors imply the selected-class budgets required
by the four-coordinate marked moment. -/
theorem selected_fourth_savings_of_real_bigO
    (σ σ' : ℝ) (hσ : σ < σ')
    (J : ℝ → ℕ → Finset ℤ) (C : ℝ → Finset ℕ) (D : ℝ → ℤ)
    (X Y : ℝ → ℝ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (hstruct : ∀ᶠ L : ℝ in atTop, ∀ b ∈ C L,
      1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ J L b, |a| ≤ D L)
    (hNupper : ∀ᶠ L : ℝ in atTop, (((N L)^4:ℕ):ℝ) ≤ Real.exp (σ*L))
    (hgeom : ∀ᶠ L : ℝ in atTop,
      0 ≤ X L ∧ 1 ≤ Y L ∧ 2 ≤ (⌈Real.exp (σ'*L)⌉₊) ∧ 1 ≤ Real.log ((⌈Real.exp (σ'*L)⌉₊)) ∧ 1 ≤ 2*L ∧
      Real.log ((⌈Real.exp (σ'*L)⌉₊)) ≤ 2*L ∧ Real.log (((⌊X L⌋₊ + ⌈Y L⌉₊ + 1:ℕ):ℝ)) ≤ 2*L ∧ ((⌈Real.exp (σ'*L)⌉₊):ℝ) ≤ Y L ∧
      (∀ p ∈ P L, p.Prime ∧ X L ≤ p ∧ (p:ℝ) ≤ X L+Y L))
    (hBV : ∀ T : ℕ, ∃ A : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊), maxReducedProgressionError (P L) (Y L) q) ≤
        A * (Y L / L^T)) :
    ∀ s : ℕ, ∀ᶠ L : ℝ in atTop, ∀ b ∈ C L,
      let W := primorial (smallRadiusCutoff L)
      let K := ⌈Real.exp (σ'*L)⌉₊
      0 ≤ X L ∧ 1 ≤ Y L ∧ 2 ≤ K ∧ 1 ≤ Real.log K ∧ 1 ≤ 2*L ∧
      Real.log K ≤ 2*L ∧ Real.log (((⌊X L⌋₊ + ⌈Y L⌉₊ + 1:ℕ):ℝ)) ≤ 2*L ∧ (K:ℝ) ≤ Y L ∧
      (N L)^4*W ≤ K ∧
      (∀ p ∈ P L, p.Prime ∧ X L ≤ p ∧ (p:ℝ) ≤ X L+Y L) ∧
      (∑ q ∈ squarefreeCorrelationModuli K, maxReducedProgressionError (P L) (Y L) q) ≤
        Y L / (2*L)^(2*((3*s+3)+1)+3+⌈((2:ℝ)^s)^2⌉₊) ∧
      ((J L b).card:ℝ)^s * (Nat.totient W:ℝ) ≤ (2*L)^(3*s+3) := by
  intro s
  let T : ℕ := 2*((3*s+3)+1)+3+⌈((2:ℝ)^s)^2⌉₊
  have hY : ∀ᶠ L : ℝ in atTop, 0 ≤ Y L := by
    filter_upwards [hgeom] with L hg
    linarith [hg.2.1]
  have hBV' := normalize_arbitrary_power_savings
    (fun L => ∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊), maxReducedProgressionError (P L) (Y L) q)
    Y hY hBV (T+1)
  have hsave : ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊), maxReducedProgressionError (P L) (Y L) q) ≤
        Y L / (2*L)^T := by
    filter_upwards [hBV',hY,eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((2:ℝ)^T)] with L he hy hL hp
    exact logarithmic_saving_absorbs_doubled_scale T _ _ L hy hL hp he
  filter_upwards [hstruct,hNupper,hgeom,hsave,small_radius_conditioned_natural_cutoff σ σ' hσ,
    eventually_ge_atTop (3:ℝ)] with L hstructL hNL hg he hcutoff hL
  intro b hb
  obtain ⟨hD,hDL,hshift⟩ := hstructL b hb
  obtain ⟨hX,hY,hK,hlog,hL1,hlogK,htop,hKY,hP⟩ := hg
  have hNsquare : (((N L)^2*(N L)^2:ℕ):ℝ) ≤ Real.exp (σ*L) := by
    convert hNL using 1 <;> push_cast <;> ring
  have hcut := hcutoff ((N L)^2) hNsquare
  have hN4 : (N L)^4 * primorial (smallRadiusCutoff L) ≤ ⌈Real.exp (σ'*L)⌉₊ := by
    convert hcut using 1 <;> ring
  have hbudget := small_radius_actual_power_budget s L (J L b) (D L) hL hD hDL hshift
  have hpow : L^(3*s+3) ≤ (2*L)^(3*s+3) := pow_le_pow_left₀ (by linarith) (by linarith) _
  exact ⟨hX,hY,hK,hlog,hL1,hlogK,htop,hKY,hN4,hP,he,hbudget.trans hpow⟩

#print axioms selected_fourth_savings_of_real_bigO
end PrimeShifts
