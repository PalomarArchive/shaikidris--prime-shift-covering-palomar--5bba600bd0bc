module
public import PartnerWindowMeanSquare
public import PartnerPoolSize

@[expose] public section

/-! # Sizes of the trimmed progression grid and its boundary -/

namespace PrimeShifts
open Filter Real Asymptotics

theorem partner_rounded_span {β : ℝ} (hβ : 0 < β) (hβ' : β < 3/4) :
    ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, 1 ≤ v → ∀ w : ℕ, PartnerModulus X v w →
      let M := ⌊X^β⌋₊/w
      0 < M ∧ (w:ℝ) ≤ X/2 ∧
      X^β/2 ≤ ((M*w:ℕ):ℝ) ∧ ((M*w+w:ℕ):ℝ) ≤ 2*X^β ∧
      ((⌊X+X^(3/4:ℝ)⌋₊+w+M*w:ℕ):ℝ) ≤ 2*X := by
  filter_upwards [eventually_gt_atTop (1:ℝ),partner_modulus_small (β/2) (by positivity),
    (tendsto_rpow_atTop (show 0 < β/2 by positivity)).eventually_ge_atTop 4,
    (tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).eventually_ge_atTop 3]
    with X hx hs hp hq v hv w hw
  let M := ⌊X^β⌋₊/w
  have hx₀ := zero_lt_one.trans hx
  have hw' : (w:ℝ) ≤ X^(β/2) := by
    rw [rpow_def_of_pos hx₀]
    exact hs v hv w hw
  have hfour : 4*(w:ℝ) ≤ X^β := calc
    _ ≤ X^(β/2) * X^(β/2) := mul_le_mul hp hw' (by positivity) (by positivity)
    _ = _ := by rw [← rpow_add hx₀,add_halves]
  have hsmall : X^β ≤ X^(3/4:ℝ) := rpow_le_rpow_of_exponent_le hx.le hβ'.le
  have hlarge : 3*X^(3/4:ℝ) ≤ X := calc
    _ ≤ X^(1/4:ℝ)*X^(3/4:ℝ) := mul_le_mul_of_nonneg_right hq (by positivity)
    _ = X := by rw [← rpow_add hx₀,show (1/4+3/4:ℝ)=1 by norm_num,rpow_one]
  have hdiff : X^β ≤ (↑(M*w):ℝ) + w := by
    have ht : ⌊X^β⌋₊ < M*w+w := by
      have h := Nat.mod_add_div ⌊X^β⌋₊ w
      have h' := Nat.mod_lt ⌊X^β⌋₊ hw.1
      rw [mul_comm w] at h
      unfold M
      omega
    exact (Nat.lt_floor_add_one (X^β)).le.trans (by exact_mod_cast Nat.succ_le_of_lt ht)
  have hh : ((M*w:ℕ):ℝ) ≤ X^β :=
    (Nat.cast_le.mpr (Nat.div_mul_le_self _ _)).trans (Nat.floor_le (by positivity))
  have hlo : X^β/2 ≤ ((M*w:ℕ):ℝ) := by linarith
  have hMpos : 0 < (↑(M*w):ℝ) := (show 0 < X^β/2 by positivity).trans_le hlo
  have hM : 0 < M := Nat.pos_of_mul_pos_right (Nat.cast_pos.mp hMpos)
  refine ⟨hM,by linarith,hlo,?_,?_⟩
  · rw [Nat.cast_add]
    linarith
  rw [Nat.cast_add,Nat.cast_add]
  linarith [Nat.floor_le (show 0 ≤ X+X^(3/4:ℝ) by positivity)]

theorem partner_absorb_endpoint_error {β B : ℝ} (hβ : 1/2 < β) (hB : 0 < B) :
    ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, 1 ≤ v → ∀ w : ℕ, PartnerModulus X v w →
      ∀ H : ℕ, X^β/2 ≤ (H:ℝ) →
        ((w.totient:ℝ) / H) * (B * √X * log X ^ 2) ≤ 1/(2*log X) := by
  let δ := (β-1/2)/2
  have hδ : 0 < δ := by unfold δ; linarith
  have hlog := (isLittleO_log_rpow_rpow_atTop 3 hδ).bound
    (show (0:ℝ) < 1/(4*B) by positivity)
  filter_upwards [eventually_gt_atTop (1:ℝ),partner_modulus_small δ hδ,hlog]
    with X hx hs hl v hv w hw H hH
  have hx₀ := zero_lt_one.trans hx
  have hL := log_pos hx
  have hh : 0 < (H:ℝ) := (show 0 < X^β/2 by positivity).trans_le hH
  have hw' : (w.totient:ℝ) ≤ X^δ := by
    rw [rpow_def_of_pos hx₀]
    exact (Nat.cast_le.mpr (Nat.totient_le w)).trans (hs v hv w hw)
  have hl' : log X ^ 3 ≤ 1/(4*B)*X^δ := by
    simpa only [rpow_ofNat,Real.norm_eq_abs,abs_of_nonneg hL.le,
      abs_of_nonneg (rpow_nonneg hx₀.le _),abs_pow] using hl
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hh (by positivity),one_mul]
  calc
    _ = 2*B*√X*w.totient*log X^3 := by ring
    _ ≤ 2*B*√X*X^δ*(1/(4*B)*X^δ) := by gcongr
    _ = √X*X^δ*X^δ/2 := by field_simp; ring
    _ = X^β/2 := by
      rw [sqrt_eq_rpow,← rpow_add hx₀,← rpow_add hx₀,
        show 1/2+δ+δ = β by unfold δ;ring]
    _ ≤ _ := hH

end PrimeShifts
