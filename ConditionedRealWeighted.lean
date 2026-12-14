module
public import ConditionedWeightedTransfer
public import ProgressionRealMax
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Direct qW embedding without squaring the divisor cutoff. -/
theorem conditioned_weighted_le_global_direct (s N W K : ℕ) (P : Finset ℕ) (Y : ℝ)
    (hW : 0 < W) (hsW : Squarefree W) (hK : N*W ≤ K) :
    (∑ q ∈ (squarefreeCorrelationModuli (N)).filter (fun q => q.Coprime W),
      (((2^s)^q.primeFactors.card : ℕ):ℝ) * maxReducedProgressionError P Y (q*W)) ≤
    ∑ q ∈ squarefreeCorrelationModuli K,
      (((2^s)^q.primeFactors.card : ℕ):ℝ) * maxReducedProgressionError P Y q := by
  classical
  let Q := (squarefreeCorrelationModuli (N)).filter (fun q => q.Coprime W)
  let f : ℕ → ℝ := fun q => (((2^s)^q.primeFactors.card : ℕ):ℝ) * maxReducedProgressionError P Y q
  have hinj : ∀ a ∈ Q, ∀ b ∈ Q, a*W = b*W → a = b := by
    intro a ha b hb h
    exact Nat.eq_of_mul_eq_mul_right hW h
  have hsub : Q.image (fun q => q*W) ⊆ squarefreeCorrelationModuli K := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    have ⟨hmem,hcop⟩ := Finset.mem_filter.mp hq
    have ⟨hi,hsq⟩ := Finset.mem_filter.mp hmem
    have ⟨hqpos,hqle⟩ := Finset.mem_Icc.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by nlinarith, (Nat.mul_le_mul_right W hqle).trans hK⟩, ?_⟩
    exact (Nat.squarefree_mul hcop).mpr ⟨hsq,hsW⟩
  have hnonneg : ∀ q ∈ squarefreeCorrelationModuli K, 0 ≤ f q := by
    intro q hq
    exact mul_nonneg (by positivity) (maxReducedProgressionError_nonneg P Y q)
  calc
    _ ≤ ∑ q ∈ Q, f (q*W) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqpos : 0 < q := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
      have hfac : q.primeFactors.card ≤ (q*W).primeFactors.card :=
        Finset.card_le_card (Nat.primeFactors_mono (dvd_mul_right q W) (by positivity))
      have hw : (2^s:ℕ)^q.primeFactors.card ≤ (2^s:ℕ)^(q*W).primeFactors.card :=
        Nat.pow_le_pow_right (by positivity) hfac
      apply mul_le_mul_of_nonneg_right _ (maxReducedProgressionError_nonneg P Y _)
      exact_mod_cast hw
    _ = ∑ q ∈ Q.image (fun q => q*W), f q := by
      symm
      exact Finset.sum_image hinj
    _ ≤ ∑ q ∈ squarefreeCorrelationModuli K, f q :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq hn => hnonneg q hq)

/-- A real-block unweighted saving controls the weighted qW error for a
single conditioned correlation, including totient normalization. -/
theorem conditioned_real_error_of_unweighted_saving (s : ℕ) :
    ∃ C Cd : ℝ, 0 ≤ C ∧ 0 ≤ Cd ∧ ∀ (X Y : ℝ) (K N W : ℕ) (P : Finset ℕ) (z : ℝ) (k : ℕ),
      0 ≤ X → 1 ≤ Y → 2 ≤ K → 1 ≤ Real.log K → 1 ≤ z → C ≤ z →
      Real.log K ≤ z → Real.log (((⌊X⌋₊ + ⌈Y⌉₊ + 1:ℕ):ℝ)) ≤ z → (K:ℝ) ≤ Y →
      0 < W → Squarefree W → N*W ≤ K →
      (∀ p ∈ P, p.Prime ∧ X ≤ p ∧ (p:ℝ) ≤ X+Y) →
      (∑ q ∈ squarefreeCorrelationModuli K, maxReducedProgressionError P Y q) ≤
        Y / z^(2*k+3+⌈((2:ℝ)^s)^2⌉₊) →
      (∑ q ∈ (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W),
        (((2^s)^q.primeFactors.card : ℕ):ℝ) * maxReducedProgressionError P Y (q*W)) /
          (Y/(Nat.totient W:ℝ)) ≤ (Nat.totient W:ℝ) * (Real.sqrt Cd / z^k) := by
  obtain ⟨C,Cd,hC,hCd,hglobal⟩ := real_max_progression_error_weighted_saving s
  refine ⟨C,Cd,hC,hCd,?_⟩
  intro X Y K N W P z k hX hY hK hlog hz hCz hlogz htop hKY hW hWsf hNK hP hsum
  have hweighted := conditioned_weighted_le_global_direct s N W K P Y hW hWsf hNK
  have hglobal' := hglobal X Y K P z k hX hY hK hlog hz hCz hlogz htop hKY hP hsum
  have hYpos : 0 < Y := by linarith
  have hφ : 0 < (Nat.totient W:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  have hnorm := (div_le_div_iff_of_pos_right hYpos).mpr hweighted
  have hmul := mul_le_mul_of_nonneg_left (hnorm.trans hglobal') hφ.le
  convert hmul using 1 <;> field_simp <;> ring

#print axioms conditioned_weighted_le_global_direct
#print axioms conditioned_real_error_of_unweighted_saving
end PrimeShifts
