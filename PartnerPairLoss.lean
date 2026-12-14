module
public import PartnerOneDrawBound
@[expose] public section

/-!
# An explicit uniform loss for a shared sample

For j ≤ Cv, k of order v/b and u of order b the relative loss is
O(vb). Each of the three costs is paid once per draw pattern.
-/

namespace PrimeShifts

private theorem pattern_power (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (1 - n*x) * (1+x)^n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    have h : (1 - ((n:ℝ)+1)*x) * (1+x) ≤ 1-n*x := by
      linarith only [show 0 ≤ ((n:ℝ)+1)*x^2 by positivity]
    linarith only [ih, mul_le_mul_of_nonneg_right h (show 0 ≤ (1+x)^n by positivity)]

private theorem pattern_falling (k j : ℕ) (hj : j ≤ k) (hk : 0 < (k:ℝ)) :
    (1 - (j:ℝ)^2/k) * (k:ℝ)^j ≤ k.descFactorial j := by
  have aux (i : ℕ) (hi : i ≤ j) :
      (1 - (i:ℝ)*j/k) * (k:ℝ)^i ≤ k.descFactorial i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := ih (by omega)
      have hij : (i:ℝ) ≤ j := by exact_mod_cast (show i ≤ j by omega)
      have hjk : (j:ℝ) ≤ k := by exact_mod_cast hj
      have he : (1 - ((i:ℝ)+1)*j/k)*k ≤ ((k:ℝ)-i)*(1-i*j/(k:ℝ)) := by
        field_simp
        linarith only [mul_le_mul_of_nonneg_right hij hk.le, show 0 ≤ (i:ℝ)^2*j by positivity]
      rw [Nat.cast_succ, pow_succ, Nat.descFactorial_succ, Nat.cast_mul,
        Nat.cast_sub (show i ≤ k by omega)]
      have hm := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hij.trans hjk))
      linarith only [hm, mul_le_mul_of_nonneg_right he (pow_nonneg hk.le i)]
  simpa only [sq] using aux j le_rfl

/-- Use J as a common real ceiling for every frequency under study. -/
noncomputable def partnerPairLoss (k : ℕ) (J u D : ℝ) : ℝ :=
  k * (2*D*u^2) + J * (4*u + J*D/k) + J^2/k

private theorem pattern_absorb (x y L : ℝ) (hx : 0 ≤ x)
    (h : (1-L)*x ≤ y) (h0 : 0 ≤ L) (h1 : L ≤ 1/2) :
    x ≤ (1+2*L)*y := by
  have hc := mul_nonneg h0 (show 0 ≤ 1-2*L by linarith)
  have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+2*L by positivity)
  linarith only [ht, mul_nonneg hc hx]

private theorem loss_step (a b x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hx : 0 ≤ x) (h : (1-a)*x ≤ 1) : (1-(a+b))*x ≤ 1-b := by
  have h1 := mul_nonneg (mul_nonneg ha hb) hx
  linarith only [h1, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hb')]

theorem partner_pair_scale (k j : ℕ) (J u D : ℝ) (hk : 0 < (k:ℝ))
    (hj : j ≤ k) (hj' : (j:ℝ) ≤ J) (hu : 0 ≤ u) (hd : 0 ≤ D)
    (hsmall : partnerPairLoss k J u D ≤ 1/2) :
    (1+2*D*u^2)^(k-j) * (k*(1+4*u)+j*D)^j ≤
      (1+2*partnerPairLoss k J u D) * (k.descFactorial j:ℝ) := by
  let x := 2*D*u^2
  let y := 4*u + j*D/(k:ℝ)
  let a : ℝ := ((k-j:ℕ):ℝ)*x
  let b : ℝ := j*y
  let c : ℝ := (j:ℝ)^2/k
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have ht : a+(b+c) ≤ partnerPairLoss k J u D := by
    unfold partnerPairLoss
    rw [add_assoc]
    refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k j)) hx)
      (add_le_add ?_ ?_)
    · have hJ := (Nat.cast_nonneg _).trans hj'
      exact mul_le_mul hj' (add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hj' hd) hk.le)) hy hJ
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hj' 2) hk.le
  have htot := ht.trans hsmall
  have hY : (k:ℝ)*(1+4*u)+j*D = (1+y)*k := by unfold y; field_simp; ring
  rw [hY, mul_pow, ← mul_assoc]
  apply pattern_absorb _ _ _ (by positivity) _ (by linarith) hsmall
  have h1 := loss_step a (b+c) ((1+x)^(k-j)) ha (add_nonneg hb hc) (by linarith)
    (by positivity) (pattern_power x hx (k-j))
  have h2 := loss_step b c ((1+y)^j) hb hc (by linarith) (by positivity) (pattern_power y hy j)
  have h3 := mul_le_mul_of_nonneg_right (sub_le_sub_left ht 1)
    (show 0 ≤ (1+x)^(k-j) by positivity)
  have h4 := mul_le_mul_of_nonneg_right (h3.trans h1) (show 0 ≤ (1+y)^j by positivity)
  have h5 := mul_le_mul_of_nonneg_right (h4.trans h2) (pow_nonneg hk.le j)
  simpa only [x, mul_assoc] using h5.trans (pattern_falling k j hj hk)

end PrimeShifts
