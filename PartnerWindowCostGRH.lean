module
public import PrimeWindowClasses
public import PartnerWindowScales
public import PartnerClippedWindows

@[expose] public section

/-! # Transfer of signed character sums to the full clipped progression grid -/

namespace PrimeShifts
open Real Finset Filter

/-- The total error is summed over all reduced classes and all starts,
with the exact integer span and with right-end clipping. -/
theorem partner_window_cost_grh (hg : DirichletGRH) {β : ℝ}
    (hβ : 0 < β) (hβ' : β < 3/4) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, 1 ≤ v →
      ∀ w : ℕ, PartnerModulus X v w →
      let H := ⌊X^β⌋₊/w*w
      let l := ⌊X⌋₊
      let r := ⌊X+X^(3/4:ℝ)⌋₊+w
      partnerTrimmedEnergy X β w ≤
        (w.totient:ℝ) * (((w:ℝ)/(H:ℝ))^2 * (A * windowCost X l r H)) +
          (w.totient:ℝ) * ((H+w:ℕ):ℝ) := by
  obtain ⟨A,hA,ha⟩ := window_prime_energy_grh hg
  refine ⟨A,hA,?_⟩
  filter_upwards [partner_rounded_span hβ hβ',eventually_ge_atTop (8:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with X hs hx hl v hv w hw
  let M := ⌊X^β⌋₊/w
  let H := M*w
  let l := ⌊X⌋₊
  let r := ⌊X+X^(3/4:ℝ)⌋₊+w
  obtain ⟨hm,hwX,_,_,hend⟩ := hs v hv w hw
  have hx₀ : 0 < X := by linarith
  have hφ := Nat.totient_pos.mpr hw.1
  have hp : 0 < H := Nat.mul_pos hm hw.1
  have hH : 0 < (H:ℝ) := by exact_mod_cast hp
  have hT : 0 < (w.totient:ℝ) := by exact_mod_cast hφ
  have hL : 0 < log X := by linarith
  have g : PrimeWindowGrid X l r H := by
    refine ⟨hx,hl,?_,hp,(Nat.lt_floor_add_one X).le,hend,?_⟩
    · exact (Nat.floor_mono (le_add_of_nonneg_right (rpow_nonneg hx₀.le (3/4:ℝ)))).trans
        (Nat.le_add_right _ _)
    exact (Nat.cast_le.mpr (Nat.div_mul_le_self _ _)).trans
      ((Nat.floor_le (by positivity : 0 ≤ X^β)).trans
        (rpow_le_rpow_of_exponent_le (by linarith) hβ'.le))
  let E := fun a n : ℕ => |partnerFullWeight w M a n - 1|
  have he (a n : ℕ) :
      E a n ^ 2 = ((w.totient:ℝ)/(H:ℝ))^2 *
        |windowTheta w a n H - (H:ℝ)/w.totient|^2 := by
    have heq : partnerFullWeight w M a n - 1 =
        ((w.totient:ℝ)/(H:ℝ))*(windowTheta w a n H - (H:ℝ)/w.totient) := by
      rw [mul_sub,div_mul_div_cancel₀ hH.ne',div_self hT.ne']
      rfl
    unfold E
    rw [heq,sq_abs,mul_pow,sq_abs]
  let S := (range w).filter (w.Coprime ·)
  have hc (a : ℕ) (ha' : a ∈ S) :
      (∑ n ∈ Ioc l r, E a n^2) ≤ ((w:ℝ)/(H:ℝ))^2 * (A * windowCost X l r H) := by
    obtain ⟨hlt,hcop⟩ := mem_filter.mp ha'
    simp_rw [he]
    rw [← mul_sum]
    have hclass := ha g w a (by linarith) (mem_range.mp hlt) hcop.symm
    refine mul_le_mul ?_ hclass (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le w)) hH.le) 2
  refine (partner_clipped_energy_le X β w E hL (fun t _ =>
    le_add_of_nonneg_left (by positivity))).trans (add_le_add ?_ le_rfl)
  unfold partnerWindowGrid
  rw [sum_product]
  refine (sum_le_sum hc).trans_eq ?_
  have hs' : S.card = w.totient := (Nat.totient_eq_card_coprime w).symm
  rw [sum_const,nsmul_eq_mul,hs']

end PrimeShifts
