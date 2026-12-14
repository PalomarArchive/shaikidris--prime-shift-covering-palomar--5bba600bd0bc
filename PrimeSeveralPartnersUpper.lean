module
public import PrimeSeveralPartnersLower
public import PNTPrimorialRatio

@[expose] public section

/-! # The several-partner construction in a prescribed block -/

namespace PrimeShifts

open Filter Finset Real

/-- An admissible list of order `t log X / log log (D/(t log X))` gives at
least `t` distinct in-block targets to the required fraction. -/
theorem severalPartner_order_upper (θ c : ℝ) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hc : 0 < c) (hc₁ : c < 1) (hP : ShortIntervalPrimeSupply θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℝ → ℝ) (t : ℝ → ℕ),
      (∀ᶠ X : ℝ in atTop, D X ≤ X^θ) → (∀ᶠ X : ℝ in atTop, 1 ≤ t X) →
      Tendsto (fun X : ℝ => D X / ((t X : ℝ) * log X)) atTop atTop →
      ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
        c * ((primesInBlock X (X^θ)).card : ℝ) ≤
          (internalSeveralPartnerSources X (X^θ) H (t X)).card ∧
        (H.card : ℝ) ≤ C * (((t X : ℝ) * log X) / log (log (D X / ((t X : ℝ) * log X)))) := by
  classical
  obtain ⟨lam, hlam, hsupply⟩ := hP
  obtain ⟨K, hK, hratio⟩ := primorial_cutoff_totient_ratio_upper
  let A : ℝ := 4 / ((1-c)*lam)
  have hA : 0 < A := by dsimp [A]; positivity
  have hAeq : (1-c)*A*lam = 4 := by dsimp [A]; field_simp
  refine ⟨2*A*K+7, by positivity, ?_⟩
  intro D t hD ht hU
  have hG := tendsto_log_atTop.comp (tendsto_log_atTop.comp hU)
  filter_upwards [hsupply, hD, ht, hU.eventually hratio, hG.eventually (eventually_ge_atTop (1 : ℝ)),
    hU.eventually (eventually_ge_atTop ((A+3)^2)), tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ)] with X hPX hDX htX hratioX hG₁ hU₁ hL₁ hX
  let Y := X^θ
  let L := log X
  let T : ℝ := t X
  let N := T*L
  let U := D X/N
  let G := log (log U)
  let w := primorial ⌊log U/(4*log 4)⌋₊
  let φ : ℝ := w.totient
  let d : ℤ := ⌈A*N*φ⌉ + (w : ℤ) + 1
  let a : ℤ := ⌊X⌋₊
  let b : ℤ := ⌊X+Y⌋₊
  let P := primesInBlock X Y
  let H := intervalResidueShifts d w
  let Q := internalSeveralPartnerSources X Y H (t X)
  have hL : 0 < L := log_pos hX
  have hT₁ : 1 ≤ T := by dsimp [T]; exact_mod_cast htX
  have hN₁ : 1 ≤ N := one_le_mul_of_one_le_of_one_le hT₁ hL₁
  have hN : 0 < N := by linarith
  have hUeq : U*N = D X := div_mul_cancel₀ _ hN.ne'
  have hUge : 1 ≤ U := by
    change (A+3)^2 ≤ U at hU₁
    nlinarith only [hU₁, hA, sq_nonneg A]
  have hY₁ : 1 ≤ Y := one_le_rpow hX.le hθ.le
  have hYX : Y ≤ X := (rpow_le_rpow_of_exponent_le hX.le hθ₁).trans_eq (rpow_one X)
  have hUX : U ≤ X := by
    have hUD : U ≤ D X := by nlinarith only [hUeq, mul_nonneg (by linarith : 0 ≤ U) (by linarith : 0 ≤ N-1)]
    exact (hUD.trans hDX).trans hYX
  have hw : 0 < w := primorial_pos _
  have hwR : 0 < (w : ℝ) := Nat.cast_pos.mpr hw
  have hw₁ : 1 ≤ (w : ℝ) := by exact_mod_cast hw
  have hφ : 0 < φ := Nat.cast_pos.mpr (Nat.totient_pos.mpr hw)
  have hφw : φ ≤ w := by dsimp [φ]; exact_mod_cast Nat.totient_le w
  have hW : (w : ℝ)^2 ≤ U := primorial_log_cutoff_sq_le U hUge
  have hwX : (w : ℝ) < X := by
    by_contra! hwX
    have hx0 : 0 ≤ X := by linarith
    have hsq := mul_le_mul hwX hwX hx0 hwR.le
    nlinarith only [hsq,hW,hUX,mul_pos (by linarith : 0 < X) (sub_pos.mpr hX)]
  have hGpos : 0 < G := by change 1 ≤ G at hG₁; linarith
  have hGle : G ≤ N := by
    have hlog : 0 < log U := log_pos (by nlinarith only [hA,hU₁,sq_nonneg A] : 1 < U)
    have h₀ : G ≤ log U := (log_le_sub_one_of_pos hlog).trans (by linarith)
    have h₁ : log U ≤ L := log_le_log (by linarith) hUX
    have h₂ : L ≤ N := by nlinarith only [mul_nonneg hL.le (sub_nonneg.mpr hT₁)]
    exact h₀.trans (h₁.trans h₂)
  have hceil : A*N*φ ≤ (⌈A*N*φ⌉ : ℝ) := Int.le_ceil _
  have hround : (⌈A*N*φ⌉ : ℝ) ≤ A*N*φ+1 := (Int.ceil_lt_add_one _).le
  have hdlo : A*N*φ ≤ (d : ℝ) := by push_cast [d]; linarith
  have hdhi : (d : ℝ) ≤ A*N*φ+(w : ℝ)+2 := by push_cast [d]; linarith
  have hwd : (w : ℤ) < d := by
    have h : (0 : ℤ) ≤ ⌈A*N*φ⌉ := by
      exact_mod_cast ((by positivity : 0 ≤ A*N*φ).trans hceil)
    dsimp [d]
    omega
  have hd : 0 < d := by omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdD : (d : ℝ) ≤ D X := by
    have hAW : (A+3)*(w : ℝ) ≤ U := by
      change (A+3)^2 ≤ U at hU₁
      nlinarith only [hU₁, hW, sq_nonneg (A+3-(w:ℝ))]
    have hDN : (d : ℝ) ≤ (A+3)*N*(w : ℝ) := by
      have hmain := mul_le_mul_of_nonneg_left hφw (by positivity : 0 ≤ A*N)
      have hwN : (w : ℝ) ≤ N*(w : ℝ) := le_mul_of_one_le_left hwR.le hN₁
      linarith only [hdhi, hmain, hwN, hw₁]
    have h := mul_le_mul_of_nonneg_right hAW hN.le
    rw [hUeq, show (A+3)*(w : ℝ)*N = (A+3)*N*w by ring] at h
    exact hDN.trans h
  have hab : a ≤ b := by
    have hfloor : ⌊X⌋₊ ≤ ⌊X+Y⌋₊ := Nat.floor_mono (by linarith)
    dsimp [a,b]
    exact_mod_cast hfloor
  have ha : X-1 ≤ (a : ℝ) := by
    have h := Nat.lt_floor_add_one X
    change X < (⌊X⌋₊ : ℝ)+1 at h
    push_cast [a]
    linarith
  have hb : (b : ℝ) ≤ X+Y := by exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ X+Y))
  have hlarge (p : ℕ) (hp : p ∈ P) : w < p := by
    have hlo : ⌊X⌋₊ < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hlo' : X < (p : ℝ) := (Nat.lt_floor_add_one X).trans_le (by
      exact_mod_cast Nat.succ_le_of_lt hlo)
    exact Nat.cast_lt.mp (hwX.trans hlo')
  have hinterval (p : ℕ) (hp : p ∈ P) : a ≤ (p : ℤ) ∧ (p : ℤ) ≤ b := by
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    dsimp [a,b]
    exact ⟨by exact_mod_cast hlo.le, by exact_mod_cast hhi⟩
  have hwindow : (((b/d-a/d+1 : ℤ) : ℝ) * (d : ℝ)) ≤ 4*Y := by
    have h := interval_window_count_mul_le a b d hd
    have hr : (((b/d-a/d+1 : ℤ) : ℝ) * (d : ℝ)) ≤ (b : ℝ) - (a : ℝ) + 2*d := by exact_mod_cast h
    linarith only [hr, ha, hb, hY₁, hdD.trans hDX]
  have hmiss : ((P \ Q).card : ℝ) ≤ ((b/d-a/d+1 : ℤ) : ℝ)*φ*T := by
    dsimp [P,Q,H,φ,T]
    exact_mod_cast intervalResidueSeveralPartners_missed_le X Y a b d w (t X) hd hw hab hlarge hinterval
  have hκ : lam * Y ≤ (P.card : ℝ) * L := (div_le_iff₀ hL).mp (by simpa only [mul_div_assoc] using hPX)
  have hmiss' : ((P \ Q).card : ℝ) ≤ (1-c)*(P.card : ℝ) := by
    apply (mul_le_mul_iff_left₀ hdR).mp
    calc
      _ ≤ (((b/d-a/d+1 : ℤ) : ℝ)*φ*T)*(d : ℝ) := mul_le_mul_of_nonneg_right hmiss hdR.le
      _ ≤ 4*Y*φ*T := by
        have h := mul_le_mul_of_nonneg_right hwindow (by positivity : 0 ≤ φ*T)
        linarith only [h]
      _ = ((1-c)*A*T*φ)*(lam*Y) := by linear_combination -(Y*φ*T)*hAeq
      _ ≤ ((1-c)*A*T*φ)*((P.card : ℝ)*L) := mul_le_mul_of_nonneg_left hκ (by positivity)
      _ = ((1-c)*(P.card : ℝ))*(A*N*φ) := by dsimp [N]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdlo (by positivity)
  have hsub : Q ⊆ P := filter_subset _ _
  have hsplit := card_sdiff_add_card_inter P Q
  rw [inter_eq_right.mpr hsub] at hsplit
  have hsum : ((P \ Q).card : ℝ) + (Q.card : ℝ) = P.card := by exact_mod_cast hsplit
  refine ⟨H, intervalResidueShifts_admissible d w (D X) hdD, by linarith only [hmiss',hsum], ?_⟩
  have hH : (H.card : ℝ) ≤ 2*((d : ℝ)/w)+1 := by
    have hwz : 0 < (w : ℤ) := by exact_mod_cast hw
    have h := intervalResidueShifts_card_le d w hwz hwd
    have h' : (H.card : ℝ) ≤ 2*(((d/(w : ℤ) : ℤ) : ℝ))+1 := by exact_mod_cast h
    have hdiv : (((d/(w : ℤ) : ℤ) : ℝ)) ≤ (d : ℝ)/w := by
      apply (le_div_iff₀ hwR).mpr
      exact_mod_cast Int.ediv_mul_le d (ne_of_gt hwz)
    linarith only [h', hdiv]
  have hsize : (d : ℝ)/w ≤ A*N*(φ/w)+3 := by
    apply (div_le_iff₀ hwR).mpr
    rw [show (A*N*(φ/w)+3)*(w : ℝ) = A*N*φ+3*w by field_simp]
    linarith only [hdhi, hw₁]
  have hscale : 1 ≤ N/G := (one_le_div hGpos).mpr hGle
  have hrate : φ/w ≤ K/G := hratioX
  have hrate' := mul_le_mul_of_nonneg_left hrate (by positivity : 0 ≤ A*N)
  have hprod : A*N*(K/G) = A*K*(N/G) := by ring
  rw [hprod] at hrate'
  change (H.card : ℝ) ≤ (2*A*K+7)*(N/G)
  linarith only [hH, hsize, hrate', hscale]

/-- Both orders in (1.2), with external targets permitted in the universal
lower bound and one prescribed-block list witnessing the internal upper bound. -/
theorem severalPartner_order (θ c : ℝ) (hθ : 1/2 < θ) (hθ₁ : θ ≤ 1)
    (hc : 0 < c) (hc₁ : c < 1) (hP : ShortIntervalPrimeSupply θ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ ∀ (D : ℝ → ℝ) (t : ℝ → ℕ),
      (∀ᶠ X : ℝ in atTop, D X ≤ X^θ) → (∀ᶠ X : ℝ in atTop, 1 ≤ t X) →
      Tendsto (fun X : ℝ => D X/((t X : ℝ)*log X)) atTop atTop →
      ∀ᶠ X : ℝ in atTop,
        let Y := X^θ
        let scale := ((t X : ℝ)*log X)/log (log (D X/((t X : ℝ)*log X)))
        (∀ H : Finset ℤ, AdmissibleShifts (D X) H →
          c * ((primesInBlock X Y).card : ℝ) ≤ (externalSeveralPartnerSources X Y H (t X)).card →
          C₁ * scale ≤ (H.card : ℝ)) ∧
        (∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
          c * ((primesInBlock X Y).card : ℝ) ≤ (internalSeveralPartnerSources X Y H (t X)).card ∧
          (H.card : ℝ) ≤ C₂ * scale) := by
  obtain ⟨C₁,hC₁,hlo⟩ := severalPartner_order_lower θ c (by linarith) hc hP
  obtain ⟨C₂,hC₂,hhi⟩ := severalPartner_order_upper θ c (by linarith) hθ₁ hc hc₁ hP
  refine ⟨C₁, max C₁ C₂,hC₁,le_max_left _ _,?_⟩
  intro D t hD ht hU
  have hG := (tendsto_log_atTop.comp (tendsto_log_atTop.comp hU)).eventually_ge_atTop 1
  filter_upwards [hlo D t ht hU,hhi D t hD ht hU,hG,eventually_gt_atTop (1 : ℝ)]
    with X hlow hu hG₁ hX
  refine ⟨hlow,?_⟩
  obtain ⟨H,hH,hcover,hCard⟩ := hu
  change 1 ≤ log (log (D X/((t X : ℝ)*log X))) at hG₁
  have hscale : 0 ≤ ((t X : ℝ)*log X)/log (log (D X/((t X : ℝ)*log X))) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg hX.le)) (by linarith)
  exact ⟨H,hH,hcover,hCard.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hscale)⟩

end PrimeShifts
