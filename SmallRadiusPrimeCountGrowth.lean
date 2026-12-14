module
public import SmallRadiusManuscriptObstructions
public import SmallRadiusPrimeBigOEndpoint
public import MomentAtomProgression
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Rounded-block prime counts tend to infinity under the same zeroth-order
von Mangoldt saving used by the obstruction. -/
theorem rounded_prime_count_tendsto_of_mangoldt
    (σ' σ₁ θ τ : ℝ) (hσ' : 0 < σ') (hσσ₁ : σ' < σ₁)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1) (hmargin : σ₁+1/2 < τ)
    (hMangoldt : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) /
          (roundedFullY θ L:ℝ)) * L^0) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ => ((roundedFullPrimes θ L).card:ℝ)) atTop atTop := by
  have hsave := rounded_full_block_prime_saving_le_one σ' σ₁ θ τ hσ' hσσ₁ hτ hτθ hθ hmargin 0
    (by simpa only [roundedFullX,roundedFullY] using hMangoldt)
  have hgeom := rounded_full_block_transfer_geometry_le_one σ' σ₁ θ τ hσ' hσσ₁ hτ hτθ hθ
  have hexpgrowth : Tendsto (fun L : ℝ => Real.exp (τ*L)/(τ*L)^2) atTop atTop := by
    have ht : Tendsto (fun L : ℝ => τ*L) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hτ).mpr tendsto_id
    simpa only [Function.comp_def] using (Real.tendsto_exp_div_pow_atTop 2).comp ht
  apply tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [hsave.eventually (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)),
    hgeom, hexpgrowth.eventually_ge_atTop (8/τ^2), eventually_ge_atTop (1:ℝ)] with L hs hg he hL
  let X : ℝ := roundedFullX L
  let Y : ℝ := roundedFullY θ L
  let P := roundedFullPrimes θ L
  have hLpos : 0 < L := by linarith
  have hYpos : 0 < Y := (Real.exp_pos _).trans_le hg.2.2.2
  have hX : 2 ≤ X := by
    have he := Real.add_one_le_exp L
    have hc := Nat.le_ceil (Real.exp L)
    dsimp [X,roundedFullX]
    linarith
  have hYX : Y ≤ X := by
    have he : Real.exp (θ*L) ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith)
    have hf := Nat.floor_le (Real.exp_pos (θ*L)).le
    have hc := Nat.le_ceil (Real.exp L)
    dsimp [Y,X,roundedFullY,roundedFullX]
    linarith
  have hN : 1 ≤ ⌈Real.exp (σ'*L)⌉₊ := Nat.one_le_ceil_iff.mpr (Real.exp_pos _)
  have herr := modulus_one_error_le_squarefree_sum P Y ⌈Real.exp (σ'*L)⌉₊ hN
  have herr' : |logPrimeResidue P 1 0 - Y| ≤ Y/2 := by
    have hh : (∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxReducedProgressionError P Y q) / Y < 1/2 := by
      simpa only [pow_zero,mul_one,roundedFullPrimes,roundedFullX,roundedFullY,P,X,Y] using hs
    have hsum := (div_lt_iff₀ hYpos).mp hh
    linarith
  have hmass : Y/2 ≤ ∑ n ∈ P, Real.log n := by
    have heq : logPrimeResidue P 1 0 = ∑ n ∈ P, Real.log n := by simp [logPrimeResidue,Nat.mod_one]
    rw [heq] at herr'
    linarith [(abs_le.mp herr').1]
  have hlogX : Real.log X ≤ L+1 := by
    have hexp : X ≤ Real.exp (L+1) := by
      have hxhi := (Nat.ceil_lt_add_one (Real.exp_pos L).le).le
      have he1 := Real.add_one_le_exp (1:ℝ)
      have heL : 1 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
      have hid : Real.exp (L+1) = Real.exp L * Real.exp 1 := Real.exp_add L 1
      dsimp [X,roundedFullX]
      nlinarith
    have h := Real.log_le_log (by linarith : 0 < X) hexp
    simpa only [Real.log_exp] using h
  have hmassUpper : (∑ n ∈ P, Real.log n) ≤ (P.card:ℝ) * (2*(L+1)) := by
    calc
      _ ≤ ∑ _n ∈ P, 2*(L+1) := by
        apply Finset.sum_le_sum
        intro n hn
        have hh := (prime_block_log_bounds X Y hX hYpos.le hYX n hn).2
        linarith
      _ = _ := by simp
  have he' : 8*L^2 ≤ Real.exp (τ*L) := by
    have hh := (le_div_iff₀ (pow_pos (mul_pos hτ hLpos) 2)).mp he
    have hid : (8/τ^2)*(τ*L)^2 = 8*L^2 := by field_simp
    linarith
  change L ≤ (P.card:ℝ)
  have hyexp : Real.exp (τ*L) ≤ Y := hg.2.2.2
  have hcardnonneg : (0:ℝ) ≤ P.card := by positivity
  have hmul : 0 ≤ (P.card:ℝ)*(L-1) := mul_nonneg hcardnonneg (by linarith)
  nlinarith

#print axioms rounded_prime_count_tendsto_of_mangoldt
end PrimeShifts
