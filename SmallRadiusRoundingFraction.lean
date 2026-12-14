module
public import SmallRadiusRoundingDifference
@[expose] public section
namespace PrimeShifts
open Finset

/-- A constant-size symmetric difference preserves a positive fraction,
provided the original population is large compared to the boundary error. -/
theorem fraction_transfer_four {α : Type*} [DecidableEq α]
    (P Q A B : Finset α) (δ : ℝ) (hA : A ⊆ P)
    (hP : (((P \ Q) ∪ (Q \ P)).card : ℕ) ≤ 4)
    (hM : (((A \ B) ∪ (B \ A)).card : ℕ) ≤ 4)
    (hδ : 0 < δ) (hlarge : 16 ≤ δ * (P.card:ℝ))
    (hfrac : δ ≤ (A.card:ℝ)/(P.card:ℝ)) :
    δ/2 ≤ (B.card:ℝ)/(Q.card:ℝ) := by
  have hPQ : (P \ Q).card ≤ 4 := (Finset.card_le_card (Finset.subset_union_left)).trans hP
  have hQP : (Q \ P).card ≤ 4 := (Finset.card_le_card (Finset.subset_union_right)).trans hP
  have hAB : (A \ B).card ≤ 4 := (Finset.card_le_card (Finset.subset_union_left)).trans hM
  have hpq : (P.card:ℝ) ≤ (Q.card:ℝ)+4 := by
    have h := Finset.card_le_card_sdiff_add_card (s := P) (t := Q)
    have hn : P.card ≤ Q.card+4 := by omega
    exact_mod_cast hn
  have hqp : (Q.card:ℝ) ≤ (P.card:ℝ)+4 := by
    have h := Finset.card_le_card_sdiff_add_card (s := Q) (t := P)
    have hn : Q.card ≤ P.card+4 := by omega
    exact_mod_cast hn
  have hab : (A.card:ℝ) ≤ (B.card:ℝ)+4 := by
    have h := Finset.card_le_card_sdiff_add_card (s := A) (t := B)
    have hn : A.card ≤ B.card+4 := by omega
    exact_mod_cast hn
  have hp : (0:ℝ) < P.card := by
    have hn : (0:ℝ) ≤ P.card := by positivity
    nlinarith
  have ha : (A.card:ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card hA
  have hδ1 : δ ≤ 1 := by
    have hdiv : (A.card:ℝ)/(P.card:ℝ) ≤ 1 := (div_le_one hp).2 ha
    exact hfrac.trans hdiv
  have hq : (0:ℝ) < Q.card := by nlinarith
  have hprod : δ*(P.card:ℝ) ≤ A.card := (le_div_iff₀ hp).mp hfrac
  apply (le_div_iff₀ hq).2
  nlinarith

/-- Transfer the missed fraction from rounded endpoints to the manuscript
interval uniformly over all shift lists, once the rounded block is large. -/
theorem rounded_missed_fraction_transfer (θ L δ : ℝ) (H : Finset ℤ)
    (hδ : 0 < δ) (hlarge : 16 ≤ δ * ((roundedFullPrimes θ L).card:ℝ))
    (hfrac : δ ≤ (((roundedFullPrimes θ L) \
      coveredPrimes (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) H).card:ℝ) /
      (roundedFullPrimes θ L).card) :
    δ/2 ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \
      coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
      (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  exact fraction_transfer_four _ _ _ _ δ (Finset.sdiff_subset)
    (rounded_full_prime_difference_bound θ L) (rounded_full_missed_difference_bound θ L H)
    hδ hlarge hfrac

#print axioms fraction_transfer_four
#print axioms rounded_missed_fraction_transfer
end PrimeShifts
