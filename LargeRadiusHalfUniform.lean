module
public import LargeRadiusHalfPairFromFour
public import SmallRadiusUniformListObstruction
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The positive right-half missed fraction is uniform over every signed
shift list obeying the large-radius budget. -/
theorem right_half_uniform_missed_fraction
    (ρ σ θ τ B : ℝ) (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ)
    (hθ : θ ≤ 1) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ+1/2 < τ) (hB : 0 ≤ B)
    (D : ℝ → ℤ) (hD : ∀ᶠ L : ℝ in atTop, L^2 ≤ (D L:ℝ) ∧ (D L:ℝ) ≤ Real.exp L)
    (hReal4 : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      (∀ a ∈ H, a ≠ 0 ∧ |a| ≤ D L) →
      (H.card:ℝ) ≤ B*L / Real.log (Real.log ((D L:ℝ)/L)) →
      δ ≤ (((primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)) \
        coveredPrimes (rightHalfStart θ L) (rightHalfLength θ L) H).card:ℝ) /
          (primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)).card := by
  classical
  let S : ℝ → Finset (Finset ℤ) := fun L =>
    (((Finset.Icc (-(D L)) (D L)).erase 0).powerset).filter
      (fun H => (H.card:ℝ) ≤ B*L / Real.log (Real.log ((D L:ℝ)/L)))
  let score : ℝ → Finset ℤ → ℝ := fun L H =>
    (((primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)) \
      coveredPrimes (rightHalfStart θ L) (rightHalfLength θ L) H).card:ℝ) /
        (primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)).card
  have hne : ∀ᶠ L : ℝ in atTop, (S L).Nonempty := by
    filter_upwards [hD,eventually_ge_atTop (Real.exp 4)] with L hd hL
    have hlog := radius_cutoff_log_le_budget L (D L:ℝ) hL hd.1
    have hK : (1:ℝ) ≤ (⌊Real.log (D L:ℝ)/4⌋₊:ℕ) := by exact_mod_cast (show 1 ≤ ⌊Real.log (D L:ℝ)/4⌋₊ by omega)
    have hden : 0 ≤ Real.log (Real.log ((D L:ℝ)/L)) := (Real.log_nonneg hK).trans hlog.2
    have hL0 : 0 ≤ L := (Real.exp_pos _).le.trans hL
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,?_⟩⟩
    simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (mul_nonneg hB hL0) hden
  have hfamily : ∀ F : ℝ → Finset ℤ, (∀ᶠ L : ℝ in atTop, F L ∈ S L) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, δ ≤ score L (F L) := by
    intro F hF
    have hradius : ∀ᶠ L : ℝ in atTop, L^2 ≤ (D L:ℝ) := hD.mono (fun _ h => h.1)
    have hb : ∀ᶠ L : ℝ in atTop,
        ((F L).card:ℝ) ≤ B*L / Real.log (Real.log ((D L:ℝ)/L)) := by
      filter_upwards [hF] with L hf
      exact (Finset.mem_filter.mp hf).2
    have hshift : ∀ᶠ L : ℝ in atTop,
        (∀ a ∈ F L, a ≠ 0) ∧ 1 ≤ D L ∧ (∀ a ∈ F L, |a| ≤ D L) ∧ (D L:ℝ) ≤ Real.exp L := by
      filter_upwards [hF,hD,eventually_ge_atTop (1:ℝ)] with L hf hd hL
      have hh := Finset.mem_filter.mp hf
      have hDpos : (1:ℤ) ≤ D L := by
        have ht : (1:ℝ) ≤ (D L:ℝ) := by nlinarith
        exact_mod_cast ht
      refine ⟨?_,hDpos,?_,hd.2⟩
      · intro a ha
        exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hh.1 ha)).1
      · intro a ha
        exact abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_erase.mp (Finset.mem_powerset.mp hh.1 ha)).2)
    exact right_half_missed_fraction_one_saving ρ σ θ τ B hρ hgap hθ hτ hτθ hmargin hB F D hradius hb hshift hReal4
  obtain ⟨δ,hδ,huniform⟩ := finite_family_lower_bound_uniform atTop S score hne hfamily
  refine ⟨δ,hδ,?_⟩
  filter_upwards [huniform] with L hL H hH hb
  have hmem : H ∈ S L := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_,hb⟩
    intro a ha
    exact Finset.mem_erase.mpr ⟨(hH a ha).1,Finset.mem_Icc.mpr (abs_le.mp (hH a ha).2)⟩
  exact hL H hmem

#print axioms right_half_uniform_missed_fraction
end PrimeShifts
