module
public import PrimeSourceLargeUniformConstant

@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

theorem large_real_radius_uniform_constant_of_distribution_savings
    (ρ σ θ τ B : ℝ) (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ)
    (hθ : θ ≤ 1) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ+1/2 < τ) (hB : 0 ≤ B)
    (hReal4 : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0))
    (hFull : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli 1,
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) / Real.exp (θ*L)) * L^0) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℝ → ℝ),
      (∀ᶠ L : ℝ in atTop, L^2 ≤ d L ∧ d L ≤ Real.exp L) →
      ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      AdmissibleShifts (d L) H →
      (H.card:ℝ) ≤ B*L / Real.log (Real.log (d L/L)) →
      δ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \ coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
          (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  obtain ⟨δ,hδ,hbound⟩ := large_radius_uniform_constant_of_distribution_savings ρ σ θ τ (2*B)
    hρ hgap hθ hτ hτθ hmargin (by positivity) hReal4 hFull
  refine ⟨δ,hδ,?_⟩
  intro d hd
  let R : ℝ → ℕ := fun L => max (⌊d L⌋₊) (⌈L^2⌉₊)
  let D : ℝ → ℤ := fun L => (R L:ℤ)
  have henv := large_radius_integer_envelope d hd
  filter_upwards [hbound,henv,hd,eventually_ge_atTop (Real.exp (Real.exp 1)),
    eventually_ge_atTop (1:ℝ)] with L hboundL he hdL hlarge hL H hH hb
  have hd0 : 0 ≤ d L := le_trans (sq_nonneg _) hdL.1
  have hR : L^2 ≤ (R L:ℝ) ∧ (R L:ℝ) ≤ 2*d L := ⟨he.1,he.2.2.2⟩
  obtain ⟨hgold,hgnew,hcomp⟩ := large_radius_double_log_le L (d L) (R L) hlarge hdL.1 hR.1 hR.2
  apply hboundL (R L) hR.1 he.2.1 H
  · intro a ha
    have hh := admissible_natAbs_bound (d L) hd0 H hH a ha
    refine ⟨hh.1,?_⟩
    have hfloor : (a.natAbs:ℝ) ≤ R L := by
      have hh' : a.natAbs ≤ ⌊d L⌋₊ := hh.2
      have hf : (a.natAbs:ℝ) ≤ (⌊d L⌋₊:ℝ) := by exact_mod_cast hh'
      exact hf.trans he.2.2.1
    have hn : a.natAbs ≤ R L := by exact_mod_cast hfloor
    have hi : (a.natAbs:ℤ) ≤ (R L:ℤ) := Int.ofNat_le.mpr hn
    simpa only [D,Int.natCast_natAbs] using hi
  · have hcard : (0:ℝ) ≤ H.card := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcomp hcard
    have hbudget' := (le_div_iff₀ hgold).mp hb
    apply (le_div_iff₀ hgnew).2
    change (H.card:ℝ)*Real.log (Real.log ((R L:ℝ)/L)) ≤ (2*B)*L
    nlinarith


#print axioms large_real_radius_uniform_constant_of_distribution_savings
end PrimeShifts
