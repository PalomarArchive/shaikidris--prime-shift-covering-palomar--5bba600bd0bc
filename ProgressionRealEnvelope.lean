module
public import ProgressionPointwiseEnvelope
@[expose] public section
namespace PrimeShifts
open Finset

/-- Pointwise prime-progression discrepancy for real-start, real-length
intervals, obtained by enclosing them in an integer interval. -/
theorem prime_residue_error_pointwise_real :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Y : ℝ) (K q a : ℕ) (P : Finset ℕ) (z : ℝ),
      0 ≤ X → 1 ≤ Y → 2 ≤ K → 1 ≤ Real.log K → 1 ≤ z → Real.log K ≤ z →
      Real.log (((⌊X⌋₊ + ⌈Y⌉₊ + 1:ℕ):ℝ)) ≤ z → 0 < q → q ≤ K → (q:ℝ) ≤ Y →
      (∀ p ∈ P, p.Prime ∧ X ≤ p ∧ (p:ℝ) ≤ X+Y) →
      |logPrimeResidue P q a - Y/(Nat.totient q:ℝ)| ≤ C*Y*z^2/(q:ℝ) := by
  obtain ⟨C,hC,hbase⟩ := prime_residue_error_pointwise
  obtain ⟨B,hB,hphi⟩ := totient_ratio_polylog
  refine ⟨3*C+3*B,by positivity,?_⟩
  intro X Y K q a P z hX hY hK hlog hz hlogz htop hq hqK hqY hP
  let A : ℕ := ⌊X⌋₊
  let V : ℕ := ⌈Y⌉₊+1
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hφ : 0 < (Nat.totient q:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have hA : (A:ℝ) ≤ X := Nat.floor_le hX
  have hA' : X < (A:ℝ)+1 := Nat.lt_floor_add_one X
  have hVstrong : Y+1 ≤ (V:ℝ) := by dsimp [V]; have hh := Nat.le_ceil Y; push_cast; linarith
  have hVlow : Y ≤ (V:ℝ) := by linarith
  have hVup : (V:ℝ) ≤ 3*Y := by
    have hh := Nat.ceil_lt_add_one (by linarith : 0 ≤ Y)
    dsimp [V]
    push_cast
    linarith
  have hqV : q ≤ V := by exact_mod_cast hqY.trans hVlow
  have hPint : ∀ p ∈ P, p.Prime ∧ A ≤ p ∧ p ≤ A+V := by
    intro p hp
    obtain ⟨hpprime,hlo,hhi⟩ := hP p hp
    refine ⟨hpprime,?_,?_⟩
    · exact_mod_cast hA.trans hlo
    · have hh : (p:ℝ) ≤ (A+V:ℕ) := by push_cast; linarith
      exact_mod_cast hh
  have htop' : Real.log (A+V) ≤ z := by
    simpa only [A,V,Nat.add_assoc,Nat.cast_add] using htop
  have hb := hbase A V K q a P z hK hlog hz hlogz htop' hq hqK hqV hPint
  have hlog0 : 0 ≤ Real.log K := by linarith
  have hlogpow : (Real.log K)^2 ≤ z^2 := pow_le_pow_left₀ hlog0 hlogz 2
  have hratio : (q:ℝ)/(Nat.totient q:ℝ) ≤ B*z^2 :=
    (hphi K q hK hlog hq hqK).trans (mul_le_mul_of_nonneg_left hlogpow hB)
  have htarget : (V:ℝ)/(Nat.totient q:ℝ) ≤ 3*B*Y*z^2/(q:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hratio (div_nonneg (show (0:ℝ) ≤ V by positivity) hqR.le)
    have hvr : (V:ℝ)/(Nat.totient q:ℝ) ≤ (V:ℝ)/(q:ℝ)*(B*z^2) := by
      convert hh using 1 <;> field_simp <;> ring
    have hvr' : (V:ℝ)/(q:ℝ)*(B*z^2) ≤ (3*Y)/(q:ℝ)*(B*z^2) := by
      gcongr
    calc
      _ ≤ (V:ℝ)/(q:ℝ)*(B*z^2) := hvr
      _ ≤ (3*Y)/(q:ℝ)*(B*z^2) := hvr'
      _ = _ := by ring
  have hbase' : |logPrimeResidue P q a - (V:ℝ)/(Nat.totient q:ℝ)| ≤ 3*C*Y*z^2/(q:ℝ) := by
    apply hb.trans
    have hh := mul_le_mul_of_nonneg_left hVup (show 0 ≤ C by linarith)
    have hz2 : 0 ≤ z^2 := sq_nonneg z
    have hh' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hz2) hqR.le
    convert hh' using 1 <;> ring
  have hdiff : |(V:ℝ)/(Nat.totient q:ℝ) - Y/(Nat.totient q:ℝ)| ≤
      (V:ℝ)/(Nat.totient q:ℝ) := by
    rw [← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hVlow) hφ.le)]
    exact div_le_div_of_nonneg_right (by linarith) hφ.le
  have hh := (abs_sub_le (logPrimeResidue P q a) ((V:ℝ)/(Nat.totient q:ℝ))
    (Y/(Nat.totient q:ℝ))).trans (add_le_add hbase' (hdiff.trans htarget))
  convert hh using 1 <;> ring

#print axioms prime_residue_error_pointwise_real
end PrimeShifts
