module
public import PartnerSieveTranslation
@[expose] public section

/-!
# The translated Selberg denominator

Local support equality suffices to use the singular factor of the
small original displacement. There is no size restriction on k.
-/

namespace PrimeShifts
open Finset

theorem partner_denominator_eq (A B z z₀ k d : ℕ) (hk : Even k) (hd : Even d)
    (hs : ∀ r : ℕ, r.Prime → r ∣ primorial z → (r ∣ k ↔ r ∣ d)) :
    selbergDenom (pairBoundingSieve A B k z hk) z₀ =
      selbergDenom (pairBoundingSieve A B d z hd) z₀ := by
  have he (n : ℕ) (hn : n ∣ primorial z) : pairDensity k n = pairDensity d n := by
    have hn0 : n ≠ 0 := ne_zero_of_dvd_ne_zero (primorial_ne_zero z) hn
    rw [pairDensity,pairDensity,ArithmeticFunction.prodPrimeFactors_apply hn0,
      ArithmeticFunction.prodPrimeFactors_apply hn0]
    refine prod_congr rfl ?_
    intro r hr
    obtain ⟨hp,hdiv,_⟩ := Nat.mem_primeFactors.mp hr
    simp only [hs r hp (dvd_trans hdiv hn)]
  unfold selbergDenom
  refine sum_congr rfl ?_
  intro n hn
  have hn' : n ∣ primorial z := Nat.dvd_of_mem_divisors (mem_filter.mp hn).1
  rw [BoundingSieve.selbergTerms_apply, BoundingSieve.selbergTerms_apply]
  change pairDensity k n * (∏ p ∈ n.primeFactors, (1-pairDensity k p)⁻¹) =
    pairDensity d n * (∏ p ∈ n.primeFactors, (1-pairDensity d p)⁻¹)
  rw [he n hn']
  congr 1
  refine prod_congr rfl ?_
  intro p hp
  rw [he p (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hn')]

noncomputable def partnerSieveCost (M d : ℕ) : ℝ :=
  2048 * singularFactor d * M / (Real.log (M:ℝ))^2 + 18 * Nat.sqrt M

/-- Sift a translated interval by k, with singular factor computed at d. -/
theorem partner_sift_translate (u M k d : ℕ) (hk : Even k) (hd : Even d)
    (hd0 : d ≠ 0) (hM : 2 ≤ M)
    (hs : ∀ r : ℕ, r.Prime → r ∣ primorial (sieveCutoffRoot M ^ 2) → (r ∣ k ↔ r ∣ d)) :
    (∑ i ∈ range M, if (primorial (sieveCutoffRoot M ^ 2)).Coprime
      ((u+i)*(u+i+k)) then (1:ℝ) else 0) ≤ partnerSieveCost M d := by
  let m := sieveCutoffRoot M
  have hm : 1 ≤ m := (cutoff_facts M (by omega)).1
  have hz : 1 ≤ m^2 := one_le_pow₀ hm
  have h := pairSieveBound_with_remainder u (u+M) k (m^2) (m^2) hk (by omega) hz
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    partner_denominator_eq _ _ _ _ k d hk hd hs] at h
  have hl : 0 < Real.log ((m:ℝ)+1) := Real.log_pos
    (by have : (1:ℝ) ≤ m := by exact_mod_cast hm
        linarith)
  have hf := singularFactor_pos d
  have hden := denominator_log_square u (u+M) m d (m^2) (m^2) hd hd0 (by omega) le_rfl le_rfl
  have hmain := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) M)
    (by positivity) hden
  rw [div_div_eq_mul_div] at hmain
  have herr : (((m^2)^2 + 1:ℕ):ℝ)^4 ≤ 18 * (Nat.sqrt M:ℝ) := by
    exact_mod_cast le_trans (Nat.le_add_right _ _) (cutoff_power_error M (by omega))
  exact h.trans (add_le_add (hmain.trans (cutoff_main_bound M d hM)) herr)

end PrimeShifts
