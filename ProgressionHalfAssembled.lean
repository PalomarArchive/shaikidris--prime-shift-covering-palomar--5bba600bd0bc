module
public import ProgressionHalfRoundingLimit
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Real right-half von Mangoldt saving implies prime-only saving on the
rounded natural right half. -/
theorem rounded_half_prime_saving_of_real_mangoldt
    (σ θ τ : ℝ) (hθ : θ ≤ 1) (hτ0 : 0 < τ) (hτ : τ < θ)
    (hmargin : σ + 1/2 < τ) (k : ℕ)
    (N : ℝ → ℕ) (hN : ∀ᶠ L : ℝ in atTop, (N L:ℝ) ≤ Real.exp (σ*L))
    (hReal : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (N L),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^k) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (N L),
        maxReducedProgressionError
          (primesInBlock (rightHalfStart θ L) (rightHalfLength θ L))
          (rightHalfLength θ L) q) / (rightHalfLength θ L:ℝ)) * L^k) atTop (𝓝 0) :=
  rounded_right_half_prime_saving_of_mangoldt σ θ τ hθ hτ0 hτ hmargin k N hN
    (rounded_half_mangoldt_saving_of_real σ θ τ hθ hτ0 hτ hmargin k N hN hReal)

/-- The corresponding eventual finite Y/L^k bound for the natural
right-half block used by the moment code. -/
theorem rounded_half_prime_finite_saving_of_real_mangoldt
    (σ θ τ : ℝ) (hθ : θ ≤ 1) (hτ0 : 0 < τ) (hτ : τ < θ)
    (hmargin : σ + 1/2 < τ) (k : ℕ)
    (N : ℝ → ℕ) (hN : ∀ᶠ L : ℝ in atTop, (N L:ℝ) ≤ Real.exp (σ*L))
    (hReal : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (N L),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^k) atTop (𝓝 0)) :
    ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (N L),
        maxReducedProgressionError
          (primesInBlock (rightHalfStart θ L) (rightHalfLength θ L))
          (rightHalfLength θ L) q) ≤ (rightHalfLength θ L:ℝ) / L^k := by
  have hl := rounded_half_prime_saving_of_real_mangoldt σ θ τ hθ hτ0 hτ hmargin k N hN hReal
  have hevent := hl.eventually (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))
  have hgeometry := rounded_right_half_geometry σ θ τ hθ hτ0 hτ N hN
  filter_upwards [hevent,hgeometry,eventually_ge_atTop (1:ℝ)] with L hsave hgeom hL
  have hpow : 0 < L^k := pow_pos (by linarith) _
  have hy : 0 < (rightHalfLength θ L:ℝ) := (Real.exp_pos _).trans_le hgeom.2.2.2
  apply (le_div_iff₀ hpow).2
  have hsave' : ((∑ q ∈ squarefreeCorrelationModuli (N L),
      maxReducedProgressionError (primesInBlock (rightHalfStart θ L) (rightHalfLength θ L))
        (rightHalfLength θ L) q) * L^k) / (rightHalfLength θ L:ℝ) ≤ 1 := by
    convert hsave.le using 1; ring
  have hh := (div_le_iff₀ hy).mp hsave'
  linarith

#print axioms rounded_half_prime_saving_of_real_mangoldt
#print axioms rounded_half_prime_finite_saving_of_real_mangoldt
end PrimeShifts
