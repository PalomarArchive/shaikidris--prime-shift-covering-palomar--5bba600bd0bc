module
public import MomentPairSupport
public import PrimeShifts.Definitions
@[expose] public section

/-! # Finite prime-hit comparison for the one-shift divisor square -/

namespace PrimeShifts
open Finset Real

private theorem finOne_eq_const_nat (d : Fin 1 → ℕ) : d = fun _ => d 0 := by
  funext i
  fin_cases i
  rfl

private theorem bounded_one_coordinate_iff (d : Fin 1 → ℕ) (N : ℕ) :
    d ∈ boundedCorrelationTuples 1 N ↔ Squarefree (d 0) ∧ d 0 ≤ N := by
  rw [mem_bounded_correlation_iff, Fin.prod_univ_one]
  constructor
  · exact fun h => ⟨h.1 0,h.2⟩
  · rintro ⟨hs,hN⟩
    refine ⟨fun i => ?_,hN⟩
    fin_cases i
    exact hs

private theorem constant_shift_append (a : ℤ) :
    Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => a) = (fun _ : Fin 2 => a) := by
  funext i
  fin_cases i <;> rfl

/-- The unweighted single-coordinate divisor sum that is squared in the
source-prime correlation. -/
noncomputable def oneShiftDivisorWeight (N : ℕ) (a : ℤ) (χ : ℝ → ℝ) (L : ℝ) (p : ℕ) : ℝ :=
  ∑ d ∈ (boundedCorrelationTuples 1 N).filter (correlationCompatible (fun _ => a) · p),
    divisorCoefficient (fun d : Fin 1 → ℕ => χ (log (d 0)/L)) d

/-- The product cutoff in the source-prime correlation is exactly the
square of the finite one-coordinate sum. -/
theorem oneShift_sieve_correlation_eq_square
    (P : Finset ℕ) (N : ℕ) (a : ℤ) (χ : ℝ → ℝ) (L ρ : ℝ)
    (hL : 0 < L) (hN : exp (ρ*L) ≤ N) (hχ : ∀ t, ρ < |t| → χ t=0) :
    divisorCorrelation P (boundedCorrelationTuples 2 (N*N)) (fun _ => a)
      (fun d => χ (log (d 0)/L)*χ (log (d 1)/L)) =
      ∑ p ∈ P, log p * (oneShiftDivisorWeight N a χ L p)^2 := by
  let A (d : Fin 1 → ℕ) := χ (log (d 0)/L)
  have hA (d : Fin 1 → ℕ) (h : N < ∏ i, d i) : A d = 0 := by
    rw [Fin.prod_univ_one] at h
    have hexp : (exp (ρ*L)) < (d 0:ℝ) := hN.trans_lt (Nat.cast_lt.mpr h)
    have ht := log_lt_log (exp_pos _) hexp
    rw [log_exp] at ht
    exact hχ _ (((lt_div_iff₀ hL).mpr ht).trans_le (le_abs_self _))
  have hPair := paired_correlation_eq_combined_cutoff P
    (fun _ : Fin 1 => a) (fun _ : Fin 1 => a) A A hA hA
  have hSq := divisorCorrelation_paired P (boundedCorrelationTuples 1 N)
    (boundedCorrelationTuples 1 N) (fun _ => a) (fun _ => a) A A
  have hi₀ : Fin.castAdd 1 (0:Fin 1) = (0:Fin 2) := by decide
  have hi₁ : Fin.natAdd 1 (0:Fin 1) = (1:Fin 2) := by decide
  simpa only [constant_shift_append,oneShiftDivisorWeight,pow_two,A,hi₀,hi₁] using hPair.symm.trans hSq

/-- Above the divisor cutoff the only divisor of a prime target in the
weight is one, with coefficient `χ 0`. -/
theorem oneShiftDivisorWeight_eq_one_of_prime (N : ℕ) (a : ℤ) (χ : ℝ → ℝ) (L : ℝ) (p q : ℕ)
    (hN : 1 ≤ N) (hχ : χ 0 = 1) (hpq : (p:ℤ)+a=q)
    (hq : q.Prime) (hlarge : N < q) :
    oneShiftDivisorWeight N a χ L p = 1 := by
  classical
  let d1 : Fin 1 → ℕ := fun _ => 1
  have hOneMem : d1 ∈ (boundedCorrelationTuples 1 N).filter (correlationCompatible (fun _ => a) · p) := by
    apply mem_filter.mpr
    refine ⟨(bounded_one_coordinate_iff d1 N).mpr ⟨squarefree_one,hN⟩,?_⟩
    intro i
    change (1:ℤ) ∣ _
    exact one_dvd _
  unfold oneShiftDivisorWeight
  rw [sum_eq_single_of_mem d1 hOneMem]
  · simp [divisorCoefficient,d1,hχ]
  · intro d hd hne
    obtain ⟨hRange,hDvd⟩ := mem_filter.mp hd
    have hle := ((bounded_one_coordinate_iff d N).mp hRange).2
    have hz := hDvd 0
    rw [hpq] at hz
    have hNat : d 0 ∣ q := by exact_mod_cast hz
    rcases (Nat.dvd_prime hq).mp hNat with h | h
    · exact (hne ((finOne_eq_const_nat d).trans (by simp [d1,h]))).elim
    · exact (hlarge.not_ge (h ▸ hle)).elim

/-- The true hit count is bounded by the correlation plus the size of
the divisor cutoff. The exceptional targets below the cutoff are counted
by an injection, and the proof permits signed shifts and external targets. -/
theorem log_mul_oneShift_hits_le_correlation_add_cutoff
    (X Y : ℝ) (N : ℕ) (a : ℤ) (χ : ℝ → ℝ) (ρ : ℝ)
    (hX : 1 < X) (hN : 1 ≤ N) (hcut : exp (ρ*log X) ≤ N)
    (hχ₀ : χ 0 = 1) (hχ : ∀ t, ρ < |t| → χ t=0) :
    log X * ((coveredPrimes X Y {a}).card:ℝ) ≤
      divisorCorrelation (primesInBlock X Y) (boundedCorrelationTuples 2 (N*N)) (fun _ => a)
        (fun d => χ (log (d 0)/log X)*χ (log (d 1)/log X)) + log X * (N+1) := by
  classical
  let P := primesInBlock X Y
  let A := coveredPrimes X Y ({a}:Finset ℤ)
  let q (p : ℕ) := ((p:ℤ)+a).toNat
  let small := A.filter (fun p => q p ≤ N)
  let large := A.filter (fun p => N < q p)
  have hTarget (p : ℕ) (hp : p ∈ A) : p ∈ P ∧ 0 ≤ (p:ℤ)+a ∧ (q p).Prime := by
    obtain ⟨hP,h,hh,hPos,hPrime⟩ := mem_filter.mp hp
    have he := mem_singleton.mp hh
    subst h
    exact ⟨hP,hPos,hPrime⟩
  have hSmall : small.card ≤ N+1 := by
    have hInject : Set.InjOn q small := by
      intro p hp r hr he
      have hposp := (hTarget p (mem_filter.mp hp).1).2.1
      have hposr := (hTarget r (mem_filter.mp hr).1).2.1
      unfold q at he
      omega
    have hSub : small.image q ⊆ range (N+1) := by
      intro t ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      exact mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hp).2)
    rw [← card_image_of_injOn hInject,← card_range (N+1)]
    exact card_le_card hSub
  have hPart : (small.card:ℝ)+large.card = A.card := by
    exact_mod_cast (show small.card+large.card=A.card by
      simpa [small,large,not_le] using card_filter_add_card_filter_not (s := A) (p := fun p => q p ≤ N))
  have hLarge : log X*(large.card:ℝ) ≤
      ∑ p ∈ P, log p * (oneShiftDivisorWeight N a χ (log X) p)^2 := by
    calc
      _ = ∑ _p ∈ large, log X := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ p ∈ large, log p * (oneShiftDivisorWeight N a χ (log X) p)^2 := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpa,hpLarge⟩ := mem_filter.mp hp
        obtain ⟨hpP,hTargetPos,hPrime⟩ := hTarget p hpa
        have hq : (p:ℤ)+a=(q p:ℤ) := (Int.toNat_of_nonneg hTargetPos).symm
        have he := oneShiftDivisorWeight_eq_one_of_prime N a χ (log X) p (q p) hN hχ₀ hq hPrime hpLarge
        have hPfloor := (mem_Ioc.mp (mem_filter.mp hpP).1).1
        have hPc : ((⌊X⌋₊:ℕ):ℝ)+1 ≤ p := by exact_mod_cast Nat.succ_le_iff.mpr hPfloor
        have hPge : X ≤ (p:ℝ) := (Nat.lt_floor_add_one X).le.trans hPc
        rw [he,one_pow,mul_one]
        exact log_le_log (zero_lt_one.trans hX) hPge
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun p hp => (hTarget p (mem_filter.mp hp).1).1)
        (fun p _ _ => mul_nonneg (log_natCast_nonneg p) (sq_nonneg _))
  rw [oneShift_sieve_correlation_eq_square P N a χ (log X) ρ (log_pos hX) hcut hχ]
  have hSmall' : (small.card:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast hSmall
  change log X*(A.card:ℝ) ≤ _
  have hTotal := congrArg (log X * ·) hPart
  nlinarith only [hTotal,hLarge,mul_le_mul_of_nonneg_left hSmall' (log_pos hX).le]

/-- Enlarging the correlation cutoff beyond the product of the two
one-coordinate cutoffs does not change the divisor square. -/
theorem oneShift_sieve_correlation_cutoff_eq
    (P : Finset ℕ) (N M : ℕ) (a : ℤ) (χ : ℝ → ℝ) (L ρ : ℝ)
    (hL : 0 < L) (hN : exp (ρ*L) ≤ N) (hM : N*N ≤ M)
    (hχ : ∀ t, ρ < |t| → χ t=0) :
    divisorCorrelation P (boundedCorrelationTuples 2 (N*N)) (fun _ => a)
      (fun d => χ (log (d 0)/L)*χ (log (d 1)/L)) =
    divisorCorrelation P (boundedCorrelationTuples 2 M) (fun _ => a)
      (fun d => χ (log (d 0)/L)*χ (log (d 1)/L)) := by
  classical
  have hVan (d : ℕ) (hd : N < d) : χ (log d/L) = 0 := by
    have hlog := log_lt_log (exp_pos (ρ*L)) (hN.trans_lt (Nat.cast_lt.mpr hd))
    rw [log_exp] at hlog
    exact hχ _ (((lt_div_iff₀ hL).mpr hlog).trans_le (le_abs_self _))
  unfold divisorCorrelation
  apply sum_congr rfl
  intro p hp
  congr 1
  apply sum_subset
  · intro d hd
    obtain ⟨hd,hcomp⟩ := mem_filter.mp hd
    obtain ⟨hSq,hPr⟩ := (mem_bounded_correlation_iff d).mp hd
    exact mem_filter.mpr ⟨(mem_bounded_correlation_iff d).mpr ⟨hSq,hPr.trans hM⟩,hcomp⟩
  · intro d hd hdLarge
    obtain ⟨hd,hcomp⟩ := mem_filter.mp hd
    have hSq := ((mem_bounded_correlation_iff d).mp hd).1
    have hMul : N*N < d 0*d 1 := by
      apply lt_of_not_ge
      intro he
      exact hdLarge (mem_filter.mpr ⟨(mem_bounded_correlation_iff d).mpr
        ⟨hSq,by simpa only [Fin.prod_univ_two] using he⟩,hcomp⟩)
    by_cases h0 : N < d 0
    · simp [divisorCoefficient,hVan _ h0]
    · have h1 : N < d 1 := lt_of_not_ge fun hh => hMul.not_ge
        (Nat.mul_le_mul (le_of_not_gt h0) hh)
      simp [divisorCoefficient,hVan _ h1]

end PrimeShifts
