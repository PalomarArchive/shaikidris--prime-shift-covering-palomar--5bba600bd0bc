module
public import PartnerPoissonLimit
@[expose] public section

/-!
# Two-sided relative losses for rare partner counts

The relation is symmetric and does not divide by a possibly zero mass.
Both multiplication and composition add their loss parameters.
-/

namespace PrimeShifts
open Real

structure PartnerRelative (x y a : ℝ) : Prop where
  left : 0 ≤ x
  right : 0 ≤ y
  cost : 0 ≤ a
  lo : (1-a)*x ≤ y
  hi : (1-a)*y ≤ x

namespace PartnerRelative
variable {x y z w a b : ℝ}

theorem refl (hx : 0 ≤ x) : PartnerRelative x x 0 :=
  ⟨hx,hx,le_rfl,by simp,by simp⟩

private theorem chain (hx : 0 ≤ x) (hz : 0 ≤ z) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : (1-a)*x ≤ y) (h2 : (1-b)*y ≤ z) : (1-(a+b))*x ≤ z := by
  by_cases h : b ≤ 1
  · linarith only [mul_nonneg (mul_nonneg ha hb) hx, h2,
      mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h)]
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx).trans hz

theorem trans (h : PartnerRelative x y a) (g : PartnerRelative y z b) :
    PartnerRelative x z (a+b) := by
  refine ⟨h.left,g.right,add_nonneg h.cost g.cost,
    chain h.left g.right h.cost g.cost h.lo g.lo,?_⟩
  rw [add_comm]
  exact chain g.right h.left g.cost h.cost g.hi h.hi

theorem mul_left (h : PartnerRelative x y a) (hz : 0 ≤ z) :
    PartnerRelative (z*x) (z*y) a := by
  refine ⟨mul_nonneg hz h.left,mul_nonneg hz h.right,h.cost,?_,?_⟩
  · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h.lo hz
  · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h.hi hz

theorem mul (h : PartnerRelative x y a) (g : PartnerRelative z w b) :
    PartnerRelative (x*z) (y*w) (a+b) := by
  have h' := h.mul_left g.left
  rw [mul_comm z x, mul_comm z y] at h'
  exact h'.trans (g.mul_left h.right)

theorem pow (h : PartnerRelative x y a) (n : ℕ) :
    PartnerRelative (x^n) (y^n) (n*a) := by
  induction n with
  | zero => simpa using refl (x := (1:ℝ)) zero_le_one
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

theorem mono (h : PartnerRelative x y a) (hab : a ≤ b) : PartnerRelative x y b :=
  ⟨h.left,h.right,h.cost.trans hab,
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hab _) h.left).trans h.lo,
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hab _) h.right).trans h.hi⟩

theorem of_abs (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (h : |x-y| ≤ a*y) : PartnerRelative x y a := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  refine ⟨hx,hy,ha,?_,by linarith⟩
  rcases le_total x y with h|h
  · linarith only [h,mul_nonneg ha hx]
  · linarith only [h₂,mul_le_mul_of_nonneg_left h ha]

theorem abs_le_target (h : PartnerRelative x y a) (ha : a ≤ 1/2) :
    |x-y| ≤ 2*a*y := by
  have h1 : x ≤ 2*y := by linarith only [h.lo, mul_le_mul_of_nonneg_right ha h.left]
  apply abs_le.mpr
  constructor
  · linarith only [h.hi,mul_nonneg h.cost h.right]
  · linarith only [h.lo,mul_le_mul_of_nonneg_left h1 h.cost]

theorem exp_of_abs (h : |x-y| ≤ a) : PartnerRelative (exp x) (exp y) a := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  refine ⟨(exp_pos _).le,(exp_pos _).le,(abs_nonneg _).trans h,?_,?_⟩
  · apply (le_div_iff₀ (exp_pos _)).mp
    rw [← exp_sub]
    linarith only [h₂,add_one_le_exp (y-x)]
  · apply (le_div_iff₀ (exp_pos _)).mp
    rw [← exp_sub]
    linarith only [h₁,add_one_le_exp (x-y)]

theorem miss_exp (hx' : x ≤ 1) :
    PartnerRelative (1-x) (exp (-x)) (x^2) := by
  refine ⟨sub_nonneg.mpr hx',(exp_pos _).le,sq_nonneg _,?_,?_⟩
  · linarith only [add_one_le_exp (-x), mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx')]
  · rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp x) (sub_nonneg.mpr hx')]

end PartnerRelative
end PrimeShifts
