module
public import LargeRadiusHalfMarkedMoment
public import LargeRadiusHalfSecondRealSaving
public import MomentActualSecondLower
public import MomentMarkedAggregate
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The orthant lower bound follows directly from the actual second-moment
asymptotic and the class-size budget, without another moment-input interface. -/
theorem actual_second_lower_of_asymptotic
    (M : ℕ) (w χ : ℝ → ℝ) (ρ β Λ C : ℝ)
    (hM : 0 < M) (hβ : 0 < β) (hΛ : 0 < Λ)
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgv : ∃ r : ℝ, 0 < r ∧ ∀ u, u < r → g u = 0)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hgmoment : (∫ u, u*(g u)^2) < β/2)
    (hχ : ContDiff ℝ ∞ χ) (hc : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hone : ∀ x, |x| ≤ β → χ x = 1) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hwformula : w = fun u => (M:ℝ) / Real.sqrt Λ * g ((M:ℝ)*u))
    (J : ℝ → Finset ℤ) (P : ℝ → Finset ℕ) (Y : ℝ → ℝ) (K : ℝ → ℕ)
    (hm : Tendsto (fun L : ℝ =>
      (∑ n ∈ P L, Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) / Y L -
      ∑ j ∈ range (M+1), momentClassCoefficient (J L) (K L) j L *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)) atTop (𝓝 0))
    (hclasssize : ∀ᶠ L : ℝ in atTop, 0 < L ∧ (J L).card *
      ((∏ p ∈ primeCutoff (K L), (p:ℝ) / ((p:ℝ)-1)) / L) ≤ C) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      (∑ j ∈ range (M+1), momentClassCoefficient (J L) (K L) j L * ((M:ℝ)/Λ)^j) / 2 - ε ≤
      (∑ n ∈ P L, Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) / Y L := by
  intro ε hε
  have herr := (Metric.tendsto_nhds.mp hm) ε hε
  filter_upwards [herr,hclasssize] with L herrL hclassL
  have hsum :
      (∑ j ∈ range (M+1), momentClassCoefficient (J L) (K L) j L * ((M:ℝ)/Λ)^j) / 2 ≤
      ∑ j ∈ range (M+1), momentClassCoefficient (J L) (K L) j L *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro j hj
    have hjM : j ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hcoef := (moment_class_coefficient_size_bound (J L) (K L) j L C hclassL.1 hclassL.2).1
    have hbound := truncated_orthant_L2_lower j M g χ β ρ Λ hM hjM hβ hΛ hg hgc hgv
      hmass hsquare hgmoment hχ hc hone hcut
    rw [← hwformula] at hbound
    have ht := mul_le_mul_of_nonneg_left hbound hcoef
    linarith
  have herr' : |(∑ n ∈ P L, Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) / Y L -
      ∑ j ∈ range (M+1), momentClassCoefficient (J L) (K L) j L *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)| < ε := by
    simpa [Real.dist_eq] using herrL
  linarith [(abs_lt.mp herr').1]

/-- The prime-hit upper bound follows directly from the marked-moment
asymptotic and the verified source/target geometry. -/
theorem prime_hit_upper_of_marked_asymptotic
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ : ℝ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hG0 : G 0 = 1)
    (J : ℝ → Finset ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (Y : ℝ → ℝ) (target : ℝ → ℤ → ℕ → ℕ) (K : ℝ → ℕ)
    (hbase : ∀ᶠ L : ℝ in atTop, 0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0) ∧
      (∀ a ∈ J L, (∀ n ∈ P L, (n:ℤ)+a = (target L a n:ℤ)) ∧
        (∀ n ∈ P L, target L a n ≠ 0)))
    (hgeometry : ∀ᶠ L : ℝ in atTop, 1 ≤ N L ∧ 0 < Y L ∧
      (∀ n ∈ P L, 1 ≤ n) ∧ (∀ n ∈ P L, ∀ a ∈ J L, N L < target L a n))
    (hmajor : Tendsto (fun L : ℝ =>
      (∑ a ∈ J L, (∑ n ∈ P L, Real.log n * ((fullPrimeMarker (target L a n) L G)^2 *
        (simplexDeletedWeight (N L) n M w χ L (J L) a)^2)) / Y L) -
      ∑ j ∈ Finset.range (M+1), (j+1 : ℝ) * markedSquareCoefficient M j w χ G *
        momentClassCoefficient (J L) (K L) (j+1) L) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      (∑ n ∈ P L, Real.log n *
        ((((J L).filter (fun a => (target L a n).Prime)).card:ℕ):ℝ) *
          (fullSimplexDivisorWeight n M w χ L (J L))^2) / Y L ≤
      (∑ j ∈ Finset.range (M+1), (j+1 : ℝ) * markedSquareCoefficient M j w χ G *
        momentClassCoefficient (J L) (K L) (j+1) L) + ε := by
  intro ε hε
  have herr := (Metric.tendsto_nhds.mp hmajor) ε hε
  filter_upwards [herr,hbase,hgeometry] with L herrL hbaseL hgeomL
  obtain ⟨hL,hNexp,hGsupport,htarget⟩ := hbaseL
  obtain ⟨hN,hY,hsource,htargetcut⟩ := hgeomL
  have htarget' : ∀ n ∈ P L, ∀ a ∈ J L, (n:ℤ)+a = (target L a n:ℤ) := by
    intro n hn a ha
    exact (htarget a ha).1 n hn
  have hineq := full_hit_count_moment_le_marker_moments (N := N L) (M := M)
    (P L) (J L) (fun n a => target L a n) w χ L ρ (Y L) G
    hN hL hY hNexp hcut hG0 hGsupport hsource htarget' htargetcut
  conv at hineq => rhs; rw [Finset.sum_div]
  have herr' : |(∑ a ∈ J L, (∑ n ∈ P L, Real.log n *
      ((fullPrimeMarker (target L a n) L G)^2 * (simplexDeletedWeight (N L) n M w χ L (J L) a)^2)) / Y L) -
      ∑ j ∈ Finset.range (M+1), (j+1 : ℝ) * markedSquareCoefficient M j w χ G *
        momentClassCoefficient (J L) (K L) (j+1) L| < ε := by
    simpa [Real.dist_eq] using herrL
  linarith [(abs_lt.mp herr').2]

#print axioms prime_hit_upper_of_marked_asymptotic
#print axioms actual_second_lower_of_asymptotic
end PrimeShifts
