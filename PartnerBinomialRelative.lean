module
public import PartnerRelativeError
@[expose] public section

/-!
# A uniform relative binomial estimate

For an empirical one-draw success probability r, write |kr-v| ≤ ηv.
All terms of the resulting error depend on the common frequency bound
J and the upper bound u for r. The formula includes j = 0.
-/

namespace PrimeShifts
open Real

noncomputable def partnerMeanLoss (k : ℕ) (J v u η : ℝ) : ℝ :=
  (J^2/k + J*η) + (J*u + k*u^2 + η*v)

private theorem relative_falling (k j : ℕ) (hk : 0 < (k:ℝ)) (hj : j ≤ k) :
    PartnerRelative (k.descFactorial j) ((k:ℝ)^j) ((j:ℝ)^2/k) := by
  have hle : (k.descFactorial j:ℝ) ≤ (k:ℝ)^j := by exact_mod_cast Nat.descFactorial_le_pow k j
  have hpos : 0 ≤ (j:ℝ)^2/k := by positivity
  refine ⟨by positivity,by positivity,hpos,?_,?_⟩
  · linarith only [hle,mul_nonneg hpos (Nat.cast_nonneg (α := ℝ) (k.descFactorial j))]
  have hj' : (j:ℝ) ≤ k := by exact_mod_cast hj
  have ht : ((k:ℝ)-j)^j ≤ k.descFactorial j := by
    have h : (k-j)^j ≤ k.descFactorial j :=
      le_trans (Nat.pow_le_pow_left (show k-j ≤ k+1-j by omega) _) (Nat.pow_sub_le_descFactorial k j)
    rw [← Nat.cast_sub hj]
    exact_mod_cast h
  have h1 : (j:ℝ)/k ≤ 1 := (div_le_one hk).mpr hj'
  have h2 := one_add_mul_le_pow (show (-2:ℝ) ≤ -((j:ℝ)/k) by linarith) j
  refine le_trans ?_ ht
  have h3 : (k:ℝ)-j = (1 + -((j:ℝ)/k))*k := by field_simp; ring
  rw [h3, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  convert h2 using 1
  ring

private theorem relative_misses (k j : ℕ) (r v η : ℝ)
    (hj : j ≤ k) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hd : |k*r-v| ≤ η*v) :
    PartnerRelative ((1-r)^(k-j)) (exp (-v)) (j*r + k*r^2 + η*v) := by
  have h0 : PartnerRelative 1 (1-r) r :=
    ⟨by norm_num,sub_nonneg.mpr hr1,hr,by simp,by nlinarith⟩
  have h1 := (h0.pow j).mul_left (pow_nonneg (sub_nonneg.mpr hr1) (k-j))
  rw [one_pow, mul_one, ← pow_add, Nat.sub_add_cancel hj] at h1
  have h2 := (PartnerRelative.miss_exp hr1).pow k
  rw [← exp_nat_mul, mul_neg] at h2
  have h3 : |-(k*r) - -v| ≤ η*v := by rw [← neg_sub', abs_neg]; exact hd
  exact (h1.trans h2).trans (PartnerRelative.exp_of_abs h3)

/-- Relative error against the exact Poisson mass, uniform in j ≤ J. -/
theorem binomial_poisson_relative (k j : ℕ) (r J v u η : ℝ)
    (hk : 0 < (k:ℝ)) (hj : j ≤ k) (hj' : (j:ℝ) ≤ J)
    (hr : 0 ≤ r) (hru : r ≤ u) (hu : u ≤ 1) (hv : 0 ≤ v) (hη : 0 ≤ η)
    (hd : |k*r-v| ≤ η*v) :
    PartnerRelative ((k.choose j:ℝ) * (r^j * (1-r)^(k-j)))
      (exp (-v) * v^j / j.factorial) (partnerMeanLoss k J v u η) := by
  have hn := (relative_falling k j hk hj).mul_left (pow_nonneg hr j)
  rw [mul_comm (r^j), ← mul_pow, mul_comm r] at hn
  have hp := (PartnerRelative.of_abs (mul_nonneg hk.le hr) hv hη hd).pow j
  have h := (hn.trans hp).mul (relative_misses k j r v η hj hr (hru.trans hu) hd)
  have hj0 := Nat.cast_nonneg (α := ℝ) j
  have hcost : ((j:ℝ)^2/k + j*η) + (j*r + k*r^2 + η*v) ≤ partnerMeanLoss k J v u η := by
    unfold partnerMeanLoss
    exact add_le_add (add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ hj0 hj' 2) hk.le)
      (mul_le_mul_of_nonneg_right hj' hη)) (add_le_add (add_le_add
        (mul_le_mul hj' hru hr (hj0.trans hj'))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hru 2) hk.le)) le_rfl)
  have hf : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  have h' := (h.mono hcost).mul_left (inv_nonneg.mpr hf.le)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at h'
  convert h' using 1
  · field_simp
  · rw [div_eq_mul_inv]; ring

end PrimeShifts
