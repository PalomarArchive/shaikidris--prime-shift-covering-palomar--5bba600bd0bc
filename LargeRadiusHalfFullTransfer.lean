module
public import LargeRadiusHalfUniform
public import ProgressionHalfIdentity
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- The real right-half source primes are a subset of the full block. -/
theorem right_half_primes_subset_full (θ L : ℝ) :
    primesInBlock (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) ⊆
      primesInBlock (Real.exp L) (Real.exp (θ*L)) := by
  have hlo : ⌊Real.exp L⌋₊ ≤ ⌊Real.exp L + Real.exp (θ*L)/2⌋₊ := by
    apply Nat.floor_le_floor
    have h := Real.exp_pos (θ*L)
    linarith
  intro n hn
  simp only [primesInBlock,Finset.mem_filter,Finset.mem_Ioc] at hn ⊢
  have he : Real.exp L + Real.exp (θ*L)/2 + Real.exp (θ*L)/2 =
      Real.exp L + Real.exp (θ*L) := by ring
  rw [he] at hn
  exact ⟨⟨lt_of_le_of_lt hlo hn.1.1,hn.1.2⟩,hn.2⟩

/-- For source-local coverage, misses in a source subset remain misses in
the larger set, for any common list of shifts. -/
theorem covered_prime_misses_mono (x y u v : ℝ) (H : Finset ℤ)
    (hsub : primesInBlock x y ⊆ primesInBlock u v) :
    (primesInBlock x y \ coveredPrimes x y H) ⊆
      (primesInBlock u v \ coveredPrimes u v H) := by
  intro n hn
  simp only [Finset.mem_sdiff,coveredPrimes,Finset.mem_filter] at hn ⊢
  refine ⟨hsub hn.1,?_⟩
  intro hc
  exact hn.2 ⟨hn.1,hc.2⟩

/-- A positive missed fraction on a subset and a positive size ratio imply
a positive missed fraction on the whole source set. -/
theorem fraction_transfer_subset {α : Type*} [DecidableEq α]
    (P Q A B : Finset α) (δ κ : ℝ)
    (hPQ : P ⊆ Q) (hAB : A ⊆ B) (hδ : 0 < δ) (hκ : 0 < κ)
    (hratio : κ ≤ (P.card:ℝ)/(Q.card:ℝ))
    (hmiss : δ ≤ (A.card:ℝ)/(P.card:ℝ)) :
    δ*κ ≤ (B.card:ℝ)/(Q.card:ℝ) := by
  have hQ : (0:ℝ) < Q.card := by
    by_contra h
    have hz : (Q.card:ℝ) = 0 := by
      have hh : (0:ℝ) ≤ Q.card := by positivity
      linarith
    rw [hz,div_zero] at hratio
    linarith
  have hP : (0:ℝ) < P.card := by
    have hp := (le_div_iff₀ hQ).mp hratio
    nlinarith
  have hr := (le_div_iff₀ hQ).mp hratio
  have hm := (le_div_iff₀ hP).mp hmiss
  have hab : (A.card:ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hAB
  apply (le_div_iff₀ hQ).2
  have hh := mul_le_mul_of_nonneg_left hr hδ.le
  nlinarith

/-- Uniform right-half misses transfer to the full block once the half-block
prime count has a positive uniform proportion of the full count. -/
theorem right_half_missed_fraction_transfers (θ L δ κ : ℝ) (H : Finset ℤ)
    (hδ : 0 < δ) (hκ : 0 < κ)
    (hratio : κ ≤ ((primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)).card:ℝ) /
      (primesInBlock (Real.exp L) (Real.exp (θ*L))).card)
    (hmiss : δ ≤ (((primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)) \
      coveredPrimes (rightHalfStart θ L) (rightHalfLength θ L) H).card:ℝ) /
        (primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)).card) :
    δ*κ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \
      coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
        (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  have hsub : primesInBlock (rightHalfStart θ L) (rightHalfLength θ L) ⊆
      primesInBlock (Real.exp L) (Real.exp (θ*L)) := by
    rw [right_half_rounded_primes_eq]
    exact right_half_primes_subset_full θ L
  exact fraction_transfer_subset _ _ _ _ δ κ hsub
    (covered_prime_misses_mono _ _ _ _ H hsub) hδ hκ hratio hmiss

/-- A uniform half-block obstruction and a uniform prime-count proportion
give the uniform full-block obstruction. -/
theorem full_block_uniform_from_half_fraction
    (ρ σ θ τ B : ℝ) (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ)
    (hθ : θ ≤ 1) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ+1/2 < τ) (hB : 0 ≤ B)
    (D : ℝ → ℤ) (hD : ∀ᶠ L : ℝ in atTop, L^2 ≤ (D L:ℝ) ∧ (D L:ℝ) ≤ Real.exp L)
    (hReal4 : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0))
    (hproportion : ∀ᶠ L : ℝ in atTop,
      (1/8:ℝ) ≤ ((primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)).card:ℝ) /
        (primesInBlock (Real.exp L) (Real.exp (θ*L))).card) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      (∀ a ∈ H, a ≠ 0 ∧ |a| ≤ D L) →
      (H.card:ℝ) ≤ B*L / Real.log (Real.log ((D L:ℝ)/L)) →
      δ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \
        coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
          (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  obtain ⟨δ,hδ,hhalf⟩ := right_half_uniform_missed_fraction ρ σ θ τ B hρ hgap hθ hτ hτθ hmargin hB D hD hReal4
  refine ⟨δ*(1/8), by positivity, ?_⟩
  filter_upwards [hhalf,hproportion] with L hh hp H hH hb
  exact right_half_missed_fraction_transfers θ L δ (1/8) H hδ (by norm_num) hp (hh H hH hb)

#print axioms full_block_uniform_from_half_fraction
#print axioms right_half_primes_subset_full
#print axioms covered_prime_misses_mono
#print axioms fraction_transfer_subset
#print axioms right_half_missed_fraction_transfers
end PrimeShifts
