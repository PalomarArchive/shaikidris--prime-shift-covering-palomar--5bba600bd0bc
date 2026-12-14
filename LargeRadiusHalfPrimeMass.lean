module
public import LargeRadiusHalfFullTransfer
public import ProgressionTransferLimit
public import MomentAtomProgression
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Logarithmic mass estimates on two prime sets imply a fixed positive
lower bound for the ratio of their cardinalities. -/
theorem half_prime_count_ratio_of_log_mass
    (P Q : Finset ℕ) (L Y : ℝ) (hL : 0 < L) (hY : 0 < Y) (hPQ : P ⊆ Q)
    (hhalf : (7/8:ℝ)*(3/8:ℝ)*Y ≤ ∑ n ∈ P, Real.log n)
    (hfull : (∑ n ∈ Q, Real.log n) ≤ (9/8:ℝ)*Y)
    (hup : ∀ n ∈ P, Real.log n ≤ 2*L)
    (hlo : ∀ n ∈ Q, L ≤ Real.log n) :
    (1/8:ℝ) ≤ (P.card:ℝ)/(Q.card:ℝ) := by
  have hPupper : (∑ n ∈ P, Real.log n) ≤ (P.card:ℝ)*(2*L) := by
    calc
      _ ≤ ∑ _n ∈ P, 2*L := Finset.sum_le_sum hup
      _ = _ := by simp
  have hQlower : (Q.card:ℝ)*L ≤ ∑ n ∈ Q, Real.log n := by
    calc
      _ = ∑ _n ∈ Q, L := by simp
      _ ≤ _ := Finset.sum_le_sum hlo
  have hPpos : (0:ℝ) < P.card := by
    have hn : (0:ℝ) ≤ P.card := by positivity
    nlinarith
  have hPQcard : (P.card:ℝ) ≤ Q.card := by exact_mod_cast Finset.card_le_card hPQ
  have hQpos : (0:ℝ) < Q.card := lt_of_lt_of_le hPpos hPQcard
  apply (le_div_iff₀ hQpos).2
  have hmult : L * (Q.card:ℝ) ≤ L * (8*(P.card:ℝ)) := by nlinarith
  have hh : (Q.card:ℝ) ≤ 8*(P.card:ℝ) := by
    by_contra hn
    have ht : 0 < L*((Q.card:ℝ)-8*(P.card:ℝ)) := mul_pos hL (by linarith)
    nlinarith
  linarith

/-- Modulus-one prime-weight savings on the full and right-half blocks
imply that the right half contains at least one eighth of all source primes. -/
theorem right_half_prime_ratio_of_modulus_one
    (ρ σ θ : ℝ) (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hστ : σ < θ) (hθ : θ ≤ 1)
    (hFull : Tendsto (fun L : ℝ =>
      (logPrimeResidue (primesInBlock (Real.exp L) (Real.exp (θ*L))) 1 0 - Real.exp (θ*L)) /
        Real.exp (θ*L)) atTop (𝓝 0))
    (hHalf : Tendsto (fun L : ℝ =>
      (logPrimeResidue (primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)) 1 0 -
        (rightHalfLength θ L:ℝ)) / (rightHalfLength θ L:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ L : ℝ in atTop,
      (1/8:ℝ) ≤ ((primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)).card:ℝ) /
        (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  have hθpos : 0 < θ := by linarith
  have hexp : Tendsto (fun L : ℝ => Real.exp (θ*L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hθpos).mpr tendsto_id)
  have hf := (Metric.tendsto_nhds.mp hFull) (1/8) (by norm_num)
  have hh := (Metric.tendsto_nhds.mp hHalf) (1/8) (by norm_num)
  filter_upwards [hf,hh,hexp.eventually_ge_atTop 8,
    right_half_four_interval_geometry ρ σ θ hρ hgap hστ hθ,eventually_ge_atTop (1:ℝ)]
    with L hf hh he hg hL
  let P := primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)
  let Q := primesInBlock (Real.exp L) (Real.exp (θ*L))
  let Y := Real.exp (θ*L)
  let H : ℝ := rightHalfLength θ L
  have hLpos : 0 < L := by linarith
  have hY : 0 < Y := Real.exp_pos _
  have hH : 0 < H := by
    obtain ⟨_,hN,_,_,_,_,hNY,_,_⟩ := hg
    have hn : 0 < rightHalfLength θ L := by omega
    change (0:ℝ) < (rightHalfLength θ L:ℝ)
    exact_mod_cast hn
  have hlen := right_half_length_rounding_error θ L
  have hHlarge : (3/8:ℝ)*Y ≤ H := by
    dsimp [H,Y] at *
    linarith [(abs_le.mp hlen).1]
  have hmassHalf : (7/8:ℝ)*H ≤ ∑ n ∈ P, Real.log n := by
    have herr : |(logPrimeResidue P 1 0-H)/H| < 1/8 := by simpa [P,H,Real.dist_eq,abs_div,abs_of_pos hH] using hh
    have herr' := (abs_lt.mp herr).1
    have ht := (lt_div_iff₀ hH).mp herr'
    have heq : logPrimeResidue P 1 0 = ∑ n ∈ P, Real.log n := by simp [logPrimeResidue,Nat.mod_one]
    rw [heq] at ht
    linarith
  have hmassFull : (∑ n ∈ Q, Real.log n) ≤ (9/8:ℝ)*Y := by
    have herr : |(logPrimeResidue Q 1 0-Y)/Y| < 1/8 := by simpa [Q,Y,Real.dist_eq,abs_div,abs_of_pos hY] using hf
    have herr' := (abs_lt.mp herr).2
    have ht := (div_lt_iff₀ hY).mp herr'
    have heq : logPrimeResidue Q 1 0 = ∑ n ∈ Q, Real.log n := by simp [logPrimeResidue,Nat.mod_one]
    rw [heq] at ht
    linarith
  have hhalf : (7/8:ℝ)*(3/8:ℝ)*Y ≤ ∑ n ∈ P, Real.log n := by linarith
  have hsub : P ⊆ Q := by
    dsimp [P,Q]
    rw [right_half_rounded_primes_eq]
    exact right_half_primes_subset_full θ L
  have hhalfLog : ∀ n ∈ P, Real.log n ≤ 2*L := by
    intro n hn
    have hprime : n.Prime := (Finset.mem_filter.mp hn).2
    have hnp : (0:ℝ) < n := by exact_mod_cast hprime.pos
    have hn' := hn
    simp only [P,primesInBlock, ← Nat.cast_add,Nat.floor_natCast,Finset.mem_filter,Finset.mem_Ioc] at hn'
    have htop : (n:ℝ) ≤ (rightHalfStart θ L:ℝ)+(rightHalfLength θ L:ℝ) := by exact_mod_cast hn'.1.2
    have hlog := Real.log_le_log hnp htop
    obtain ⟨_,_,_,_,_,htoplog,_,_,_⟩ := hg
    exact hlog.trans htoplog
  have hfullLog : ∀ n ∈ Q, L ≤ Real.log n := by
    intro n hn
    have hX : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    have hYX : Real.exp (θ*L) ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith)
    have hlog := (prime_block_log_bounds (Real.exp L) (Real.exp (θ*L)) hX (Real.exp_pos _).le hYX n hn).1
    simpa only [Real.log_exp] using hlog
  exact half_prime_count_ratio_of_log_mass P Q L Y hLpos hY hsub hhalf hmassFull hhalfLog hfullLog

/-- A normalized sum of progression errors controls the signed
modulus-one prime-weight error. -/
theorem modulus_one_prime_mass_from_saving
    (P : ℝ → Finset ℕ) (Y : ℝ → ℝ) (N : ℝ → ℕ)
    (hY : ∀ᶠ L : ℝ in atTop, 0 < Y L) (hN : ∀ᶠ L : ℝ in atTop, 1 ≤ N L)
    (hsaving : Tendsto (fun L : ℝ =>
      (∑ q ∈ squarefreeCorrelationModuli (N L), maxReducedProgressionError (P L) (Y L) q) / Y L)
        atTop (𝓝 0)) :
    Tendsto (fun L : ℝ => (logPrimeResidue (P L) 1 0 - Y L) / Y L) atTop (𝓝 0) := by
  apply squeeze_zero_norm' ?_ hsaving
  filter_upwards [hY,hN] with L hy hn
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hy]
  exact div_le_div_of_nonneg_right (modulus_one_error_le_squarefree_sum (P L) (Y L) (N L) hn) hy.le

/-- Full-block modulus-one and right-half four-block von Mangoldt savings
supply the right-half prime-count proportion. -/
theorem right_half_prime_ratio_of_mangoldt_savings
    (ρ σ θ τ : ℝ) (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ)
    (hθ : θ ≤ 1) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ+1/2 < τ)
    (hFull : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli 1,
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) / Real.exp (θ*L)) * L^0) atTop (𝓝 0))
    (hHalf : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^0) atTop (𝓝 0)) :
    ∀ᶠ L : ℝ in atTop,
      (1/8:ℝ) ≤ ((primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)).card:ℝ) /
        (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  have hστ : σ < θ := by linarith
  have hhalfcut : ∀ᶠ L : ℝ in atTop, (((⌈Real.exp (ρ*L)⌉₊)^4:ℕ):ℝ) ≤ Real.exp (σ*L) := by
    filter_upwards [rounded_four_divisor_level_bounds ρ σ hρ hgap] with L h
    exact h.2.2
  have hfullcut : ∀ᶠ L : ℝ in atTop, ((1:ℕ):ℝ) ≤ Real.exp (0*L) := by simp
  have hfullsave := prime_progression_saving_of_mangoldt_saving 0 θ hθ (by linarith : (0:ℝ)+1/2 < θ)
    0 (fun _ => 1) hfullcut hFull
  have hhalfsave := rounded_half_prime_saving_of_real_mangoldt σ θ τ hθ hτ hτθ hmargin 0
    (fun L => (⌈Real.exp (ρ*L)⌉₊)^4) hhalfcut hHalf
  have hFullMass := modulus_one_prime_mass_from_saving
    (fun L => primesInBlock (Real.exp L) (Real.exp (θ*L))) (fun L => Real.exp (θ*L)) (fun _ => 1)
    (by filter_upwards [] with L; exact Real.exp_pos _) (by simp)
    (by simpa only [pow_zero,mul_one] using hfullsave)
  have hHalfY : ∀ᶠ L : ℝ in atTop, 0 < (rightHalfLength θ L:ℝ) := by
    filter_upwards [right_half_four_interval_geometry ρ σ θ hρ hgap hστ hθ] with L hg
    have hh : 0 < rightHalfLength θ L := by omega
    exact_mod_cast hh
  have hHalfN : ∀ᶠ L : ℝ in atTop, 1 ≤ (⌈Real.exp (ρ*L)⌉₊)^4 := by
    filter_upwards [right_half_four_interval_geometry ρ σ θ hρ hgap hστ hθ] with L hg
    omega
  have hHalfMass := modulus_one_prime_mass_from_saving
    (fun L => primesInBlock (rightHalfStart θ L) (rightHalfLength θ L))
    (fun L => (rightHalfLength θ L:ℝ)) (fun L => (⌈Real.exp (ρ*L)⌉₊)^4)
    hHalfY hHalfN (by simpa only [pow_zero,mul_one] using hhalfsave)
  exact right_half_prime_ratio_of_modulus_one ρ σ θ hρ hgap hστ hθ hFullMass hHalfMass

theorem full_block_uniform_from_distribution_savings
    (ρ σ θ τ B : ℝ) (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ)
    (hθ : θ ≤ 1) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ+1/2 < τ) (hB : 0 ≤ B)
    (D : ℝ → ℤ) (hD : ∀ᶠ L : ℝ in atTop, L^2 ≤ (D L:ℝ) ∧ (D L:ℝ) ≤ Real.exp L)
    (hReal4 : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0))
    (hFull : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli 1,
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) / Real.exp (θ*L)) * L^0) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      (∀ a ∈ H, a ≠ 0 ∧ |a| ≤ D L) →
      (H.card:ℝ) ≤ B*L / Real.log (Real.log ((D L:ℝ)/L)) →
      δ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \
        coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
          (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  apply full_block_uniform_from_half_fraction ρ σ θ τ B hρ hgap hθ hτ hτθ hmargin hB D hD hReal4
  exact right_half_prime_ratio_of_mangoldt_savings ρ σ θ τ hρ hgap hθ hτ hτθ hmargin hFull (hReal4 0)

#print axioms full_block_uniform_from_distribution_savings
#print axioms right_half_prime_ratio_of_mangoldt_savings
#print axioms modulus_one_prime_mass_from_saving
#print axioms right_half_prime_ratio_of_modulus_one
#print axioms half_prime_count_ratio_of_log_mass
end PrimeShifts
