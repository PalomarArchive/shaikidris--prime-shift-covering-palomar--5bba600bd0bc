module
public import PartnerSieveDenominator
@[expose] public section

/-!
# An affine pair sieve by averaging over origins

For a fixed index i the acceptable origins t contain one residue for
every unit modulo m. The average therefore costs at most m/φ(m).
The singular factor is evaluated at m times the original difference.
-/

namespace PrimeShifts
open Finset

private theorem partner_unit_count (m i : ℕ) [NeZero m] :
    (m.totient:ℝ) ≤ ∑ t : ZMod m, if m.Coprime (t.val+i) then (1:ℝ) else 0 := by
  rw [sum_boole, Nat.cast_le, ← ZMod.card_units_eq_totient m, ← card_univ]
  let f (u : (ZMod m)ˣ) : ZMod m := (u:ZMod m) - i
  apply card_le_card_of_injOn f
  · intro u _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    apply Nat.Coprime.symm
    rw [← ZMod.isUnit_iff_coprime, Nat.cast_add,ZMod.natCast_zmod_val]
    simp [f]
  · intro u _ v _ he
    unfold f at he
    exact Units.ext (sub_left_injective he)

private theorem partner_average_origins (m : ℕ) [NeZero m] (I : Finset ℕ)
    (B : ℝ) (h : ∀ t : ZMod m, (∑ i ∈ I,
      if m.Coprime (t.val+i) then (1:ℝ) else 0) ≤ B) :
    (I.card:ℝ)*m.totient ≤ m*B := by
  calc
    _ = ∑ _i ∈ I, (m.totient:ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ I, ∑ t : ZMod m, if m.Coprime (t.val+i) then (1:ℝ) else 0 :=
      sum_le_sum (fun i _ => partner_unit_count m i)
    _ ≤ _ := by
      rw [sum_comm]
      refine (sum_le_card_nsmul _ _ B (fun t _ => h t)).trans ?_
      rw [card_univ, ZMod.card, nsmul_eq_mul]

/-- Any selected set of indices giving simultaneous primes can be used.
The initial value a need not be prime. The displacement d is positive.
The stride w may share factors with d. -/
theorem partner_affine_sieve (M a w d m : ℕ) (I : Finset ℕ)
    (hM : 2 ≤ M) (hm : 0 < m) (he : Even m) (hw : w ∣ m) (hd : 0 < d)
    (hI : I ⊆ range M) (hpair : ∀ i ∈ I, (a+w*i).Prime ∧ (a+d+w*i).Prime ∧
      sieveCutoffRoot M^2 < a+w*i) :
    (I.card:ℝ)*m.totient ≤ m * partnerSieveCost M (m*d) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let z := sieveCutoffRoot M^2
  obtain ⟨k,hk,hkd⟩ := partner_crt_translate m w z d 0 hw
  have hk' := Nat.modEq_zero_iff_dvd.mp hk
  have hev := even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp he) hk')
  apply partner_average_origins
  intro t
  obtain ⟨u,ht,ha⟩ := partner_crt_translate m w z a t.val hw
  have hbound := partner_sift_translate u M k (m*d) hev (he.mul_right d)
    (Nat.mul_pos hm hd).ne' hM (fun _ hr hz => partner_crt_support hw hk' hkd hr hz)
  refine le_trans ?_ hbound
  refine le_trans (b := ∑ i ∈ I, if (primorial z).Coprime
      ((u+i)*(u+i+k)) then (1:ℝ) else 0) ?_
    (sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => by split <;> norm_num))
  apply sum_le_sum
  intro i hi
  obtain ⟨hp,hq,hz⟩ := hpair i hi
  by_cases h : m.Coprime (t.val+i)
  · simp only [ite_eq_left h,ite_eq_left (partner_crt_pair ht ha hk' hkd hp hq hz h),le_rfl]
  · rw [ite_eq_right h]
    split <;> norm_num

end PrimeShifts
