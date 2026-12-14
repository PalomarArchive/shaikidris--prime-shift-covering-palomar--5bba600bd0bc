module
public import PrimeSeveralPartnersLower
public import PrimeSeveralPartnersSingular
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # The sharp lower coefficient from a uniform one-shift estimate -/

namespace PrimeShifts

open Filter Finset Real Asymptotics
open scoped Topology

private theorem selectedSeveralPartner_ratio_bounds (D : ℝ → ℝ) (t : ℝ → ℕ) (b : ℝ) (hb : 0 < b)
    (hU : Tendsto (fun X : ℝ => D X/((t X : ℝ)*log X)) atTop atTop) :
    ∀ᶠ X : ℝ in atTop,
      let U := D X/((t X : ℝ)*log X)
      U ≤ 2*U*log (log U)/b ∧ 2*U*log (log U)/b ≤ U^2 := by
  have hG := tendsto_log_atTop.comp (tendsto_log_atTop.comp hU)
  have hLogSmall := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1)).bound
    (show 0 < b/2 by positivity)
  filter_upwards [hU.eventually hLogSmall,hU.eventually_ge_atTop 2,hG.eventually_ge_atTop (b/2)]
    with X hSmall hU₂ hG
  let U := D X/((t X : ℝ)*log X)
  change 2 ≤ U at hU₂
  have hU₀ : 0 < U := by linarith
  have hL : 0 ≤ log U := log_nonneg (by linarith)
  have hsmall : log U ≤ b/2*U := by
    change ‖log U ^ (1 : ℝ)‖ ≤ b/2*‖U ^ (1 : ℝ)‖ at hSmall
    simpa only [rpow_one,Real.norm_eq_abs,abs_of_nonneg hL,abs_of_pos hU₀] using hSmall
  have hG' : log (log U) ≤ log U := (log_le_sub_one_of_pos (log_pos (by linarith))).trans (by linarith)
  change b/2 ≤ log (log U) at hG
  constructor
  · apply (le_div_iff₀ hb).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hG hU₀.le]
  · apply (div_le_iff₀ hb).mpr
    nlinarith only [mul_le_mul_of_nonneg_right (hG'.trans hsmall) hU₀.le]

/-- Every coefficient strictly below the claimed bound gives an eventual
lower bound on the size of a list, uniformly across the lists. -/
theorem severalPartner_sharp_lower_of_hit_bound {θ c b : ℝ}
    (hθ : 1/2 < θ) (hθ₁ : θ ≤ 1) (hc : 0 < c) (hb : 0 < b)
    (hb₁ : b < (θ-1/2)*c/(2*exp eulerMascheroniConstant))
    (hShiftBound : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ a : ℤ, a ≠ 0 → (a.natAbs : ℝ) ≤ X →
      ((coveredPrimes X (X^θ) {a}).card : ℝ)*(log X)^2/X^θ ≤
        (2/(θ-1/2)+ε)*‖∏' p : ℕ, singularPrimeFactor 2 (fun _ => a) p‖+ε)
    (hMass : Tendsto (fun X : ℝ => ((primesInBlock X (X^θ)).card : ℝ)*log X/X^θ) atTop (𝓝 1))
    (D : ℝ → ℝ) (t : ℝ → ℕ) (hD : ∀ᶠ X : ℝ in atTop, D X ≤ X^θ)
    (ht : ∀ᶠ X : ℝ in atTop, 1 ≤ t X)
    (hU : Tendsto (fun X : ℝ => D X/((t X : ℝ)*log X)) atTop atTop) :
    ∀ᶠ X : ℝ in atTop, ∀ H : Finset ℤ, AdmissibleShifts (D X) H →
      c * ((primesInBlock X (X^θ)).card : ℝ) ≤ (externalSeveralPartnerSources X (X^θ) H (t X)).card →
      b * (((t X : ℝ)*log X)/log (log (D X/((t X : ℝ)*log X)))) ≤ (H.card : ℝ) := by
  let A := 2/(θ-1/2)
  let g := exp eulerMascheroniConstant
  have hα : 0 < θ-1/2 := by linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hg : 0 < g := exp_pos _
  have hgap₀ : b*A*g < c := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2*g)).mp hb₁
    dsimp [A]
    rw [show b*(2/(θ-1/2))*g = (b*(2*g))/(θ-1/2) by ring]
    exact (div_lt_iff₀ hα).mpr (by linarith)
  let E (δ : ℝ) := c*(1-δ) - b*((A+δ)*(g+δ)*(1+δ)+δ)
  have hE₀ : 0 < E 0 := by dsimp [E]; linarith only [hgap₀]
  have hcont : Continuous E := by dsimp [E]; fun_prop
  have hnear : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < E δ :=
    hcont.continuousAt.continuousWithinAt.tendsto.eventually (eventually_gt_nhds hE₀)
  have hpositive : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hgap⟩ := (hpositive.and hnear).exists
  change 0 < c*(1-δ)-b*((A+δ)*(g+δ)*(1+δ)+δ) at hgap
  let N (X : ℝ) := (t X : ℝ)*log X
  let U (X : ℝ) := D X/N X
  let G (X : ℝ) := log (log (U X))
  let V (X : ℝ) := 2*U X*G X/b
  have hVrange := selectedSeveralPartner_ratio_bounds D t b hb hU
  have hV : Tendsto V atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [hVrange,hU.eventually_ge_atTop M] with X hVX hMX
    exact hMX.trans hVX.1
  have hG := tendsto_log_atTop.comp (tendsto_log_atTop.comp hU)
  filter_upwards [hMass.eventually (eventually_gt_nhds (show 1-δ < 1 by linarith)),
    hShiftBound δ hδ,
    hV.eventually (eventually_selected_singular_norm_sum_le δ hδ), hVrange, hD, ht,
    hU.eventually_ge_atTop 2,hG.eventually_ge_atTop (max 1 (log 2/δ)),eventually_gt_atTop (1 : ℝ)]
    with X hMassX hShift hSum hVX hDX htX hUX hGX hX H hH hcover
  by_contra! hcard
  let Y := X^θ
  let L := log X
  let B := b*N X/G X
  have hG₁ : 1 ≤ G X := (le_max_left _ _).trans hGX
  have hG₀ : 0 < G X := by linarith
  have hL : 0 < L := log_pos hX
  have hY : 0 < Y := rpow_pos_of_pos (by linarith) _
  have hN : 0 < N X := mul_pos (Nat.cast_pos.mpr (by omega)) hL
  have hB : 0 < B := by dsimp [B]; positivity
  have hCardB : (H.card : ℝ) ≤ B := by
    simpa only [B,N,G,U,mul_div_assoc] using hcard.le
  change 2 ≤ U X at hUX
  have hU₀ : 0 < U X := by linarith
  have hD₀ : 0 ≤ D X := by
    have hu : U X*N X = D X := div_mul_cancel₀ _ hN.ne'
    rw [← hu]
    positivity
  have hBcap : B ≤ b*N X := div_le_self (by positivity) hG₁
  have hlogU : 0 < log (U X) := log_pos (by linarith)
  have hlogV : log (log (V X)) ≤ (1+δ)*G X := by
    have hlog : log (V X) ≤ 2*log (U X) := by
      simpa only [log_pow,Nat.cast_ofNat] using log_le_log (hU₀.trans_le hVX.1) hVX.2
    have hpos := hlogU.trans_le (log_le_log hU₀ hVX.1)
    have hbound := log_le_log hpos hlog
    rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) hlogU.ne'] at hbound
    change log (log (V X)) ≤ log 2+G X at hbound
    have hδG := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hGX)
    change log 2 ≤ G X*δ at hδG
    linarith only [hbound,hδG]
  have hVeq : 2*D X/B = V X := by dsimp [B,V,U]; field_simp
  have hsing := hSum (D X) B H hD₀ hB hVeq hH hCardB
  have hsing' : ∑ a ∈ H, ‖∏' p : ℕ, singularPrimeFactor 2 (fun _ => a) p‖ ≤
      (g+δ)*(1+δ)*b*N X := by
    have h := mul_le_mul_of_nonneg_left hlogV (show 0 ≤ (g+δ)*B by positivity)
    refine hsing.trans (h.trans_eq ?_)
    dsimp [B]
    field_simp
  have hHits := severalPartnerSources_mul_le_hits X Y H (t X)
  have hHitsR : ((externalSeveralPartnerSources X Y H (t X)).card : ℝ)*(t X : ℝ) ≤
      ∑ a ∈ H, ((coveredPrimes X Y {a}).card : ℝ) := by exact_mod_cast hHits
  have hlow : c*(1-δ)*N X ≤ (∑ a ∈ H, ((coveredPrimes X Y {a}).card : ℝ))*L^2/Y := by
    have hh := mul_le_mul_of_nonneg_right hcover (show 0 ≤ (t X : ℝ) by positivity)
    have h₁ := mul_le_mul_of_nonneg_right (hh.trans hHitsR) (show 0 ≤ L^2/Y by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hMassX.le (show 0 ≤ c*N X by positivity)
    calc
      _ = (1-δ)*(c*N X) := by ring
      _ ≤ (((primesInBlock X Y).card : ℝ)*L/Y)*(c*N X) := h₂
      _ ≤ _ := by convert h₁ using 1 <;> dsimp [N,L] <;> ring
  have hup : (∑ a ∈ H, ((coveredPrimes X Y {a}).card : ℝ))*L^2/Y ≤
      (A+δ)*(∑ a ∈ H, ‖∏' p : ℕ, singularPrimeFactor 2 (fun _ => a) p‖)+δ*(H.card : ℝ) := by
    have hYX : Y ≤ X := (rpow_le_rpow_of_exponent_le hX.le hθ₁).trans_eq (rpow_one X)
    have hpoint (a : ℤ) (ha : a ∈ H) : ((coveredPrimes X Y {a}).card : ℝ)*L^2/Y ≤
        (A+δ)*‖∏' p : ℕ, singularPrimeFactor 2 (fun _ => a) p‖+δ := by
      have haFloor : (a.natAbs : ℝ) ≤ (⌊D X⌋₊ : ℝ) := by
        exact_mod_cast (admissible_natAbs_bound (D X) hD₀ H hH a ha).2
      have haX : (a.natAbs : ℝ) ≤ X :=
        haFloor.trans ((Nat.floor_le hD₀).trans (hDX.trans hYX))
      exact hShift a (hH a ha).1 haX
    calc
      _ = ∑ a ∈ H, ((coveredPrimes X Y {a}).card : ℝ)*L^2/Y := by
        rw [sum_mul,sum_div]
      _ ≤ _ := by
        have h := sum_le_sum hpoint
        simpa only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_comm δ] using h
  have hmassbound := (hlow.trans hup).trans
    (add_le_add (mul_le_mul_of_nonneg_left hsing' (by positivity))
      (mul_le_mul_of_nonneg_left (hCardB.trans hBcap) hδ.le))
  have himpossible : 0 < (c*(1-δ)-b*((A+δ)*(g+δ)*(1+δ)+δ))*N X := mul_pos hgap hN
  linarith only [hmassbound,himpossible]

end PrimeShifts
