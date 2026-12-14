module
public import MomentPairSimplex
public import MomentConditionedPointBound
public import MomentConditionedDimensions
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- Enlarging a divisor cutoff past the support of a test does not alter its
class-conditioned correlation. -/
theorem conditioned_correlation_enlarge_cutoff {m : ℕ}
    (P : Finset ℕ) (W K K' : ℕ) (h : Fin m → ℤ) (f : (Fin m → ℕ) → ℝ)
    (hle : K ≤ K') (hsupport : ∀ d, K < ∏ i, d i → f d = 0) :
    divisorCorrelation P ((boundedCorrelationTuples m K).filter (fun d => ∀ i, (d i).Coprime W)) h f =
      divisorCorrelation P ((boundedCorrelationTuples m K').filter (fun d => ∀ i, (d i).Coprime W)) h f := by
  classical
  unfold divisorCorrelation
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  apply Finset.sum_subset
  · intro d hd
    obtain ⟨⟨hd,hcop⟩,hcompat⟩ := Finset.mem_filter.mp hd |>.imp_left Finset.mem_filter.mp
    have ⟨hsf,hprod⟩ := (mem_bounded_correlation_iff d).mp hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(mem_bounded_correlation_iff d).mpr ⟨hsf,hprod.trans hle⟩,hcop⟩,hcompat⟩
  · intro d hd hnot
    obtain ⟨⟨hd,hcop⟩,hcompat⟩ := Finset.mem_filter.mp hd |>.imp_left Finset.mem_filter.mp
    have ⟨hsf,hprod⟩ := (mem_bounded_correlation_iff d).mp hd
    have hlarge : K < ∏ i, d i := by
      by_contra hh
      have hk : ∏ i, d i ≤ K := by omega
      apply hnot
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(mem_bounded_correlation_iff d).mpr ⟨hsf,hk⟩,hcop⟩,hcompat⟩
    simp [divisorCoefficient, hsupport d hlarge]

/-- The actual paired moment correlation is independent of enlarging its
cutoff beyond the two simplex support budgets. -/
theorem conditioned_fixed_correlation_enlarge_cutoff
    (M j k : ℕ) (w χ : ℝ → ℝ) (L ρ : ℝ) (N K : ℕ)
    (P : Finset ℕ) (Y : ℝ) (b : ℕ) (S T : Finset ℤ)
    (hL : 0 < L) (hN : Real.exp ((ρ+ρ)*L) ≤ N)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0) (hle : N ≤ K) :
    conditionedFixedCorrelation M j k w χ L N P Y b S T =
      conditionedFixedCorrelation M j k w χ L K P Y b S T := by
  classical
  by_cases hs : S.card = j
  · by_cases ht : T.card = k
    · simp only [conditionedFixedCorrelation, dite_eq_left hs, dite_eq_left ht]
      congr 1
      apply conditioned_correlation_enlarge_cutoff _ _ N K _ _ hle
      intro d hd
      exact cumulativeSimplex_pair_product_cutoff M j k N w χ L ρ hL hN hχ d hd
    · simp [conditionedFixedCorrelation,ht]
  · simp [conditionedFixedCorrelation,hs]

/-- Any two cutoffs beyond the support give the same actual correlation. -/
theorem conditioned_fixed_correlation_cutoff_independent
    (M j k : ℕ) (w χ : ℝ → ℝ) (L ρ : ℝ) (N K : ℕ)
    (P : Finset ℕ) (Y : ℝ) (b : ℕ) (S T : Finset ℤ)
    (hL : 0 < L) (hN : Real.exp ((ρ+ρ)*L) ≤ N)
    (hK : Real.exp ((ρ+ρ)*L) ≤ K) (hχ : ∀ x, ρ ≤ |x| → χ x = 0) :
    conditionedFixedCorrelation M j k w χ L N P Y b S T =
      conditionedFixedCorrelation M j k w χ L K P Y b S T := by
  calc
    _ = conditionedFixedCorrelation M j k w χ L (max N K) P Y b S T :=
      conditioned_fixed_correlation_enlarge_cutoff M j k w χ L ρ N (max N K) P Y b S T hL hN hχ (le_max_left _ _)
    _ = _ := (conditioned_fixed_correlation_enlarge_cutoff M j k w χ L ρ K (max N K) P Y b S T hL hK hχ (le_max_right _ _)).symm

/-- The real class-conditioned second moment expands using any combined
cutoff beyond the support, including the paper's rounded cutoff. -/
theorem conditioned_second_moment_by_arbitrary_cutoff {N M : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (w χ : ℝ → ℝ) (L ρ Y : ℝ) (b K : ℕ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N)
    (hK : Real.exp ((ρ+ρ)*L) ≤ K)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hgood : ∀ a ∈ J, shiftGoodInClass (primorial (smallRadiusCutoff L)) b a)
    (hnz : ∀ n ∈ P.filter (fun n => n % primorial (smallRadiusCutoff L) = b),
      ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    (∑ n ∈ P.filter (fun n => n % primorial (smallRadiusCutoff L) = b),
      Real.log n * (fullSimplexDivisorWeight n M w χ L J)^2) /
        (Y / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) =
      ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        ∑ S ∈ J.powerset.filter (fun S => S.card = j),
          ∑ T ∈ J.powerset.filter (fun T => T.card = k),
            conditionedFixedCorrelation M j k w χ L K P Y b S T := by
  rw [conditioned_second_moment_by_dimension (N := N) P J w χ L ρ Y b hL hN hχ hgood hnz]
  have hNN : Real.exp ((ρ+ρ)*L) ≤ (N*N:ℕ) := by
    rw [show (ρ+ρ)*L = ρ*L+ρ*L by ring, Real.exp_add]
    exact_mod_cast mul_self_le_mul_self (Real.exp_pos (ρ*L)).le hN
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  exact conditioned_fixed_correlation_cutoff_independent M j k w χ L ρ (N*N) K P Y b S T hL hNN hK hχ

#print axioms conditioned_second_moment_by_arbitrary_cutoff
#print axioms conditioned_fixed_correlation_enlarge_cutoff
end PrimeShifts
