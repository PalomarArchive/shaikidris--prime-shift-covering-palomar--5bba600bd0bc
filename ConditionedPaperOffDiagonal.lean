module
public import ConditionedGivenPaper
public import MomentConditionedAggregate
public import MomentTruncatedPaired
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped Topology SchwartzMap ContDiff

/-- Unequal actual subset correlations cancel on both paper blocks; all
remaining terms are controlled by the union-size mass bound. -/
theorem conditioned_offdiagonal_paper_sum (M j k : ℕ) (w χ : ℝ → ℝ)
    (η r : ℝ) (hη : 0 < η) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, η ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (σ ρ σ' κ θ τ : ℝ) (hσ : 0 < σ) (hσρ : σ < ρ) (hρσ' : ρ < σ')
    (hσ'κ : σ' < κ) (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (hmargin : κ+1/2 < τ)
    (hησ : η+η ≤ σ)
    (hFull : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ' L),
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) /
          Real.exp (θ*L)) * L^(2*((j+k)+5)+3+⌈((2:ℝ)^(j+k))^2⌉₊)) atTop (𝓝 0))
    (hHalf : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ' L),
        maxMangoldtBlockError (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^(2*((j+k)+5)+3+⌈((2:ℝ)^(j+k))^2⌉₊)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (Q : Finset (Finset ℤ × Finset ℤ))
        (D : ℤ) (b : ℕ) (C0 : ℝ),
      Q ⊆ J.powerset.product J.powerset →
      (∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ p.1 ≠ p.2) →
      1 ≤ D → (D:ℝ) ≤ L^2 →
      (∀ x ∈ J, x ≠ 0) → (∀ x ∈ J, |x| ≤ D) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W → 0 ≤ C0 →
      (J.card:ℝ)*(((W:ℝ)/(Nat.totient W:ℝ))/L) ≤ C0 →
      let N := paperCorrelationCutoff σ L
      |∑ p ∈ Q, conditionedFixedCorrelation M j k w χ L N
        (primesInBlock (Real.exp L) (Real.exp (θ*L))) (Real.exp (θ*L)) b p.1 p.2| ≤
          ε * ∑ t ∈ Finset.range (j+k+1), (4*C0)^t ∧
      |∑ p ∈ Q, conditionedFixedCorrelation M j k w χ L N
        (primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2)) (Real.exp (θ*L)/2) b p.1 p.2| ≤
          ε * ∑ t ∈ Finset.range (j+k+1), (4*C0)^t := by
  classical
  obtain ⟨F,Z,hF,hFc,hmatch,hFs,hrep,hl,hright⟩ :=
    truncatedSimplex_paired_correlation_faces M j k w χ η r hη hr hw hwcompact hχ hcut hvanish
  have hsimplex : ∀ x : Fin (j+k) → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0 := by
    intro x hx hsum
    exact hFs x hx (by linarith)
  have hcanonical := paired_orthant_match_canonical M j k w χ F hmatch
  obtain ⟨C,Cd,hC,hCd,hpattern,hcorr⟩ :=
    conditioned_paper_blocks_with_real_scale_given F Z hrep hFc hF σ ρ σ' κ θ τ
      hσ hσρ hρσ' hσ'κ hτ hτθ hθ hmargin hsimplex hFull hHalf
  intro ε hε
  filter_upwards [hcorr ε hε, eventually_gt_atTop (0:ℝ)] with L hc hLpos
  intro J Q D b C0 hQ hdim hD hDL hnz hbound W hb hbc hC0 hmass N
  let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
  have hW : 0 < W := primorial_pos _
  have hφ : 0 < (Nat.totient W:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  have hd : 0 < d := by dsimp [d]; positivity
  let f : (Fin (j+k) → ℕ) → ℝ := fun a =>
    truncatedCumulativeSimplexTest M w χ L j (fun i => a (Fin.castAdd k i)) *
      truncatedCumulativeSimplexTest M w χ L k (fun i => a (Fin.natAdd j i))
  have hfm : ∀ a, (f a:ℂ) = F (WithLp.toLp 2 (fun i => Real.log (a i)/L)) := by
    intro a
    simpa only [f,Complex.ofReal_mul] using (hcanonical L hLpos a).symm
  have hpoint : ∀ p ∈ Q,
      |conditionedFixedCorrelation M j k w χ L N
        (primesInBlock (Real.exp L) (Real.exp (θ*L))) (Real.exp (θ*L)) b p.1 p.2| ≤ d^((p.1 ∪ p.2).card)*ε ∧
      |conditionedFixedCorrelation M j k w χ L N
        (primesInBlock (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2)) (Real.exp (θ*L)/2) b p.1 p.2| ≤ d^((p.1 ∪ p.2).card)*ε := by
    intro p hp
    obtain ⟨hs,ht,hne⟩ := hdim p hp
    have hsub := hQ hp
    obtain ⟨hS,hT⟩ := Finset.mem_product.mp hsub
    obtain ⟨hn,hbnd⟩ := appended_subset_shifts_bounded J p.1 p.2 D hs ht
      (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp hT) hnz hbound
    have hzero := ordered_subsets_kernel_zero Z p.1 p.2 hs ht hne hl hright
    have hh := hc (Fin.append (p.1.orderEmbOfFin hs) (p.2.orderEmbOfFin ht)) D f b
      hD hDL hn hbnd hfm hb hbc
    dsimp only at hh
    rw [paired_shiftValues_eq_union p.1 p.2 hs ht, hzero] at hh
    simp only [Complex.zero_re, mul_zero, sub_zero] at hh
    simpa only [conditionedFixedCorrelation, dite_eq_left hs, dite_eq_left ht, f, d, W, N] using hh
  have hK : ∀ p ∈ Q, (p.1 ∪ p.2).card ≤ j+k := by
    intro p hp
    obtain ⟨hs,ht,_⟩ := hdim p hp
    simpa [hs,ht] using Finset.card_union_le p.1 p.2
  have hgeom : (∑ t ∈ Finset.range (j+k+1), (4*(J.card:ℝ)*d)^t) ≤
      ∑ t ∈ Finset.range (j+k+1), (4*C0)^t := by
    have hbase : 4*(J.card:ℝ)*d ≤ 4*C0 := by dsimp [d]; nlinarith
    exact Finset.sum_le_sum (fun t ht => pow_le_pow_left₀ (by positivity) hbase t)
  have hsum (e : Finset ℤ × Finset ℤ → ℝ)
      (he : ∀ p ∈ Q, |e p| ≤ d^((p.1 ∪ p.2).card)*ε) :
      |∑ p ∈ Q, e p| ≤ ε * ∑ t ∈ Finset.range (j+k+1), (4*C0)^t := by
    have hp : ∀ p ∈ Q, |e p| ≤ 0 + ε * (1/d)^(-((p.1 ∪ p.2).card : ℤ)) := by
      intro p hp'
      have hh := he p hp'
      have hinv : (1/d)^(-((p.1 ∪ p.2).card : ℤ)) = d^((p.1 ∪ p.2).card) := by
        simp [one_div, zpow_neg, zpow_natCast, ← inv_pow]
      simpa only [zero_add,hinv,mul_comm] using hh
    have hh := subsetPairs_total_error_bound_bounded J Q (j+k) hQ hK (1/d) 0 ε
      (one_div_pos.mpr hd) hε.le e hp
    have hh' : |∑ p ∈ Q, e p| ≤ ε * ∑ t ∈ Finset.range (j+k+1), (4*(J.card:ℝ)*d)^t := by
      simpa [one_div, div_eq_mul_inv] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_left hgeom hε.le)
  exact ⟨hsum _ (fun p hp => (hpoint p hp).1), hsum _ (fun p hp => (hpoint p hp).2)⟩

#print axioms conditioned_offdiagonal_paper_sum
end PrimeShifts
