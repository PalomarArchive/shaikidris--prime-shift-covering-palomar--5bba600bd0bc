module
public import PrimeSeveralPartnersShiftEstimate
public import DistributionMangoldtIdentity
public import DistributionEndpointBridge
@[expose] public section

/-! # Prescribed-block progression savings from uniform endpoints -/

namespace PrimeShifts

open Filter Finset Real
open scoped Topology

/-- Square-root endpoint error, uniform over reduced residue classes,
gives the source level at each fixed exponent below `θ - 1/2`. -/
theorem prescribed_primeProgressionSaving_of_endpoint
    {θ : ℝ} (hθ : 1/2 < θ) (hθ₁ : θ ≤ 1)
    (hEstimate : ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ T/2 →
      ∀ a : ℕ, a < q → a.Coprime q → ∀ u : ℝ, T/2 ≤ u → u ≤ 2*T →
        |endpointResidue ⌊u⌋₊ q a - u/q.totient| ≤ B*sqrt T*(log T)^2) :
    PrescribedPrimeProgressionSaving θ := by
  intro σ hσ hσ₁ k
  let s := (σ+(θ-1/2))/2
  let τ := (s+1/2+θ)/2
  have hs : σ < s := by dsimp [s]; linarith
  have hs₀ : 0 < s := hσ.trans hs
  have hs₁ : s < θ-1/2 := by dsimp [s]; linarith
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hτ₁ : τ < θ := by dsimp [τ]; linarith
  have hMargin : s+1/2 < τ := by dsimp [τ]; linarith
  have hGap : 0 < θ-s-1/2 := by linarith
  let K := paperCorrelationCutoff σ
  let X (L : ℝ) := exp L
  let Y (L : ℝ) := exp (θ*L)
  have hGeometry := real_full_correlation_geometry σ s θ τ hσ hs hτ hτ₁ hθ₁ hMargin
  have hData : ∀ᶠ L : ℝ in atTop,
      (K L:ℝ) ≤ exp (s*L) ∧ 1 ≤ X L+Y L ∧ X L+Y L ≤ 2*exp L ∧ exp (τ*L) ≤ Y L := by
    filter_upwards [hGeometry,eventually_ge_atTop (0:ℝ)] with L hG hL
    have hX₁ : 1 ≤ X L := one_le_exp hL
    have hY := (exp_pos (θ*L)).le
    have hYX : Y L ≤ X L := exp_le_exp.mpr (by nlinarith)
    exact ⟨hG.1,by linarith,by dsimp [X] at hYX ⊢; linarith,
      exp_le_exp.mpr (by nlinarith)⟩
  apply prime_progression_two_log_budget s τ hMargin k K X Y hData
  obtain ⟨B,hB,hEndpoint⟩ := hEstimate
  have hSmall := (pow_mul_exp_neg_mul_tendsto_zero hGap (k+2)).const_mul (2*B)
  rw [mul_zero] at hSmall
  apply squeeze_zero_norm' ?_ hSmall
  filter_upwards [hData,tendsto_exp_atTop.eventually hEndpoint,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (log 2/(1-s))] with L hData hEndpoint hL hThreshold
  have hL₀ : 0 < L := by linarith
  have hY₀ : 0 < Y L := exp_pos _
  have hX₀ : 0 < X L := exp_pos _
  have hH : Y L ≤ X L := exp_le_exp.mpr (by nlinarith)
  have hLevel : exp (s*L) ≤ X L / 2 := by
    have hh := (div_le_iff₀ (show 0 < 1-s by linarith)).mp hThreshold
    have hh' := exp_le_exp.mpr (show log 2 ≤ L-s*L by linarith)
    rw [exp_log (by norm_num),exp_sub] at hh'
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    have hb := (le_div_iff₀ (exp_pos (s*L))).mp hh'
    dsimp [X]
    linarith
  have hPoint (q : ℕ) (hq : q ∈ squarefreeCorrelationModuli (K L)) :
      maxMangoldtBlockError (X L) (Y L) q ≤ (2*B)*sqrt (X L)*L^2 := by
    have hqOne := (mem_Icc.mp (mem_filter.mp hq).1).1
    have hqUpper : (q:ℝ) ≤ X L/2 :=
      (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hq).1).2).trans (hData.1.trans hLevel)
    classical
    unfold maxMangoldtBlockError
    apply Finset.sup'_le
    intro a ha
    split_ifs with ha'
    · obtain ⟨haq,hcop⟩ := ha'
      have hend := hEndpoint q hqOne hqUpper a haq hcop
      have hStart := hend (X L) (by linarith) (by linarith)
      have hStop := hend (X L+Y L) (by linarith) (by linarith)
      rw [← source_mangoldt_kernel_eq,sourceMangoldtKernel,
        residue_interval_eq_endpoint_sub _ _ _ _ (Nat.floor_mono (by linarith : X L ≤ X L+Y L))]
      rw [show endpointResidue ⌊X L+Y L⌋₊ q a-endpointResidue ⌊X L⌋₊ q a-Y L/q.totient =
        (endpointResidue ⌊X L+Y L⌋₊ q a-(X L+Y L)/q.totient) -
        (endpointResidue ⌊X L⌋₊ q a-X L/q.totient) by ring]
      have hb := (abs_sub _ _).trans (add_le_add hStop hStart)
      have hlog : log (X L) = L := log_exp L
      rw [hlog] at hb
      exact hb.trans_eq (by ring)
    · positivity
  have hSum (q : ℕ) : 0 ≤ maxMangoldtBlockError (X L) (Y L) q := by
    unfold maxMangoldtBlockError
    have hb := Finset.le_sup' (f := fun a : ℕ => if a < q ∧ a.Coprime q then
      |mangoldtBlockResidue (X L) (Y L) q a-Y L/q.totient| else 0)
      (Finset.mem_insert_self 0 (Finset.range q))
    split_ifs at hb <;> linarith [abs_nonneg (mangoldtBlockResidue (X L) (Y L) q 0-Y L/q.totient)]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
    (div_nonneg (sum_nonneg (fun q _ => hSum q)) hY₀.le) (pow_nonneg hL₀.le k))]
  have hCard : ((squarefreeCorrelationModuli (K L)).card:ℝ) ≤ exp (s*L) := by
    apply le_trans _ hData.1
    have hsub : squarefreeCorrelationModuli (K L) ⊆ Icc 1 (K L) :=
      fun q hq => (mem_filter.mp hq).1
    exact_mod_cast (show (squarefreeCorrelationModuli (K L)).card ≤ K L by
      simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hsub)
  have hFinite :
      (∑ q ∈ squarefreeCorrelationModuli (K L),maxMangoldtBlockError (X L) (Y L) q) ≤
      exp (s*L)*((2*B)*sqrt (X L)*L^2) :=
    (sum_le_sum hPoint).trans (by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hCard (by positivity))
  have hNorm := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hFinite hY₀.le)
    (pow_nonneg hL₀.le k)
  apply hNorm.trans_eq
  dsimp [X,Y]
  rw [sqrt_eq_rpow,← exp_mul, pow_add]
  have he : exp (s*L)*exp (L*(1/2))/exp (θ*L) = exp (-((θ-s-1/2)*L)) := by
    rw [← exp_add,← exp_sub]
    congr 1 <;> ring
  rw [← he]
  ring

end PrimeShifts
