module
public import PrimeWindowCost
public import PartnerWindowScales

@[expose] public section

/-! # Absorption of the weighted window cost at the Appendix B scale -/

namespace PrimeShifts

open Filter Real Asymptotics

private theorem quantitative_decay_cost_subpower {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, exp (a*partnerDecayScale X v) ≤ X^δ := by
  have hpow := (tendsto_rpow_atTop (show (0:ℝ)<2/3 by norm_num)).comp tendsto_log_atTop
  filter_upwards [hpow.eventually_ge_atTop (a/δ),eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1] with X hh hx hA v
  have hL := log_pos hx
  have hu : partnerIntensityMax X ≤ (log X)^(1/3:ℝ) :=
    rpow_le_rpow (div_nonneg hL.le (zero_le_one.trans hA))
      (div_le_self hL.le hA) (by norm_num)
  change a/δ ≤ (log X)^(2/3:ℝ) at hh
  rw [rpow_def_of_pos (zero_lt_one.trans hx),exp_le_exp]
  calc
    _ ≤ a*(log X)^(1/3:ℝ) := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hu) ha.le
    _ ≤ ((log X)^(2/3:ℝ)*δ)*(log X)^(1/3:ℝ) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hh) (rpow_nonneg hL.le _)
    _ = δ*((log X)^(2/3:ℝ)*(log X)^(1/3:ℝ)) := by ring
    _ = _ := by rw [← rpow_add hL,show (2/3+1/3:ℝ)=1 by norm_num,rpow_one,mul_comm]

/-- The zero sum, the endpoint remainder, and the clipped boundary each
cost at most one unit of the target energy at every fixed radius in the
manuscript range. The decay coefficient may be any fixed positive real. -/
theorem quantitative_window_cost_absorb {β A a : ℝ}
    (hβ : 37/100 < β) (hβ' : β < 3/4) (hA : 0 < A) (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, 1 ≤ v → ∀ w : ℕ, PartnerModulus X v w →
      let H := (⌊X^β⌋₊/w)*w
      let l := ⌊X⌋₊
      let r := ⌊X+X^(3/4:ℝ)⌋₊+w
      (w.totient:ℝ) * (((w:ℝ)/(H:ℝ))^2 * (A * windowCost X l r H)) +
        (w.totient:ℝ) * ((H+w:ℕ):ℝ) ≤
        3 * ((w.totient:ℝ) * X^(3/4:ℝ)) * exp (-(a * partnerDecayScale X v)) := by
  let δ := min (1/100:ℝ) (min ((β-1/3)/8) ((3/4-β)/8))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hδ₁ : δ ≤ 1/100 := min_le_left _ _
  have hδ₂ : δ ≤ (β-1/3)/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃ : δ ≤ (3/4-β)/8 := (min_le_right _ _).trans (min_le_right _ _)
  have hβ₀ : 0 < β := by linarith
  have hlog := (isLittleO_log_rpow_rpow_atTop 4 hδ).bound
    (show 0 < 1/(12*A) by positivity)
  filter_upwards [partner_rounded_span hβ₀ hβ',partner_modulus_small δ hδ,
    quantitative_decay_cost_subpower ha hδ,(tendsto_rpow_atTop hδ).eventually_ge_atTop 2,
    hlog,tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),eventually_gt_atTop (1:ℝ)]
    with X hSpan hMod hExp ht₂ hlog hL₁ hx v hv w hw
  let H := (⌊X^β⌋₊/w)*w
  let l := ⌊X⌋₊
  let r := ⌊X+X^(3/4:ℝ)⌋₊+w
  let L := log X
  let Y := X^(3/4:ℝ)
  let t := X^δ
  let q := exp (a*partnerDecayScale X v)
  let N := ((r-l:ℕ):ℝ)
  have hX₀ := zero_lt_one.trans hx
  have hL := log_pos hx
  have hY : 0 < Y := rpow_pos_of_pos hX₀ _
  have hY₁ : 1 ≤ Y := one_le_rpow hx.le (by norm_num)
  have ht : 0 ≤ t := rpow_nonneg hX₀.le _
  have hq : 0 < q := exp_pos _
  have hq' : q ≤ t := hExp v
  have hW : (w:ℝ) ≤ t := by
    change (w:ℝ) ≤ X^δ
    rw [rpow_def_of_pos hX₀]
    exact hMod v hv w hw
  have hW' : (w:ℝ) ≤ Y := hW.trans (rpow_le_rpow_of_exponent_le hx.le (by linarith))
  obtain ⟨_,_,hH,hBoundary,_⟩ := hSpan v hv w hw
  have hH' : 0 < (H:ℝ) := (show 0 < X^β/2 by positivity).trans_le hH
  have hN : N ≤ 3*Y := by
    have hlr : l ≤ r := (Nat.floor_mono (le_add_of_nonneg_right hY.le)).trans (Nat.le_add_right _ _)
    dsimp only [N]
    rw [Nat.cast_sub hlr]
    dsimp only [r,l]
    rw [Nat.cast_add]
    have hf := Nat.floor_le (add_nonneg hX₀.le hY.le)
    have hl := Nat.lt_floor_add_one X
    change (⌊X+Y⌋₊:ℝ) ≤ X+Y at hf
    change (⌊X+Y⌋₊:ℝ) + w - (⌊X⌋₊:ℝ) ≤ 3*Y
    linarith only [hf,hl,hW',hY₁]
  have hN₀ : 0 ≤ N := Nat.cast_nonneg _
  have hlog' : L^4 ≤ (1/(12*A))*t := by
    simpa only [rpow_ofNat,Real.norm_eq_abs,abs_of_nonneg hL.le,
      abs_of_nonneg (rpow_nonneg hX₀.le δ),abs_pow] using hlog
  have hlog4 : 12*A*L^4 ≤ t := by
    refine (mul_le_mul_of_nonneg_left hlog' (by positivity)).trans_eq ?_
    field_simp
  have hlog2 : A*L^2 ≤ t := by
    have h₂ : 1 ≤ L^2 := one_le_pow₀ hL₁
    have h₄ : L^2 ≤ L^4 := by
      nlinarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg L)]
    refine (mul_le_mul_of_nonneg_left h₄ hA.le).trans ?_
    exact (mul_le_mul_of_nonneg_right (show A ≤ 12*A by linarith) (by positivity)).trans hlog4
  have htPow : t*t^2*t*X^(2/3:ℝ) = X^(2/3+4*δ) := by
    rw [show t*t^2*t = t^4 by ring]
    change (X^δ)^4 * X^(2/3:ℝ) = _
    rw [← rpow_mul_natCast hX₀.le,← rpow_add hX₀]
    congr 1
    push_cast
    ring
  have hPow₁ : X^(2/3+4*δ) ≤ Y :=
    rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hPow₂ : X^(2/3+4*δ) ≤ X^(2*β) :=
    rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hFirst : A*L^2*(w:ℝ)^2*q*X^(2/3:ℝ) ≤ Y := by
    calc
      _ ≤ t*t^2*t*X^(2/3:ℝ) := by gcongr
      _ = _ := htPow
      _ ≤ _ := hPow₁
  have hRemainder : A*(w:ℝ)^2*N*X^(2/3:ℝ)*L^4/(H:ℝ)^2*q ≤ Y := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos hH')).mpr
    calc
      _ ≤ A*t^2*(3*Y)*X^(2/3:ℝ)*L^4*t := by gcongr
      _ = (12*A*L^4)*(Y/4)*(t^2*t*X^(2/3:ℝ)) := by ring
      _ ≤ t*(Y/4)*(t^2*t*X^(2/3:ℝ)) := by gcongr
      _ = (Y/4)*X^(2/3+4*δ) := by rw [← htPow]; ring
      _ ≤ (Y/4)*X^(2*β) := mul_le_mul_of_nonneg_left hPow₂ (by positivity)
      _ = Y*(X^β/2)^2 := by
        have hpow : (X^β)^2 = X^(2*β) := by
          rw [← rpow_mul_natCast hX₀.le]
          congr 1
          push_cast
          ring
        rw [div_pow,hpow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hH 2) hY.le
  have hEnd : ((H+w:ℕ):ℝ)*q ≤ Y := by
    calc
      _ ≤ (2*X^β)*t := by gcongr
      _ ≤ (t*X^β)*t := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ht₂ (by positivity)) ht
      _ = X^(β+2*δ) := by
        change (X^δ*X^β)*X^δ = _
        rw [← rpow_add hX₀,← rpow_add hX₀]
        congr 1
        ring
      _ ≤ _ := rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hRpow : (X^(1/3:ℝ))^2 = X^(2/3:ℝ) := by
    rw [← rpow_mul_natCast hX₀.le]
    norm_num
  change (w.totient:ℝ) * (((w:ℝ)/(H:ℝ))^2 * (A * windowCost X l r H)) +
    w.totient * ((H+w:ℕ):ℝ) ≤ 3*((w.totient:ℝ)*Y)*exp (-(a*partnerDecayScale X v))
  rw [exp_neg,← div_eq_mul_inv]
  apply (le_div_iff₀ hq).mpr
  have hExpand : (((w:ℝ)/(H:ℝ))^2*(A*windowCost X l r H))*q =
      A*L^2*(w:ℝ)^2*q*X^(2/3:ℝ) + A*(w:ℝ)^2*N*X^(2/3:ℝ)*L^4/(H:ℝ)^2*q := by
    unfold windowCost windowHeight windowRemainder
    rw [mul_pow,hRpow]
    field_simp [hH'.ne']
    dsimp only [L,N] <;> ring
  have hTogether : A*L^2*(w:ℝ)^2*q*X^(2/3:ℝ) +
      A*(w:ℝ)^2*N*X^(2/3:ℝ)*L^4/(H:ℝ)^2*q + ((H+w:ℕ):ℝ)*q ≤ 3*Y := by
    linarith only [hFirst,hRemainder,hEnd]
  calc
    _ = (w.totient:ℝ) *
        ((((w:ℝ)/(H:ℝ))^2*(A*windowCost X l r H))*q + ((H+w:ℕ):ℝ)*q) := by ring
    _ = (w.totient:ℝ) * (A*L^2*(w:ℝ)^2*q*X^(2/3:ℝ) +
        A*(w:ℝ)^2*N*X^(2/3:ℝ)*L^4/(H:ℝ)^2*q + ((H+w:ℕ):ℝ)*q) := by rw [hExpand]
    _ ≤ (w.totient:ℝ)*(3*Y) := mul_le_mul_of_nonneg_left hTogether (Nat.cast_nonneg _)
    _ = _ := by ring

end PrimeShifts
