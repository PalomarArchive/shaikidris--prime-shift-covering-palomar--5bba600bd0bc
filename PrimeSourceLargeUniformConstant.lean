module
public import LargeRadiusRealRounding
public import SmallRadiusUniformListObstruction

@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- On large integer radii, a common missed-fraction constant holds uniformly
across both radii and lists. The displayed distribution savings are inputs. -/
theorem large_radius_uniform_constant_of_distribution_savings
    (ρ σ θ τ B : ℝ) (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ)
    (hθ : θ ≤ 1) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ+1/2 < τ) (hB : 0 ≤ B)
    (hReal4 : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0))
    (hFull : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli 1,
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) / Real.exp (θ*L)) * L^0) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ (N : ℕ),
      L^2 ≤ (N:ℝ) → (N:ℝ) ≤ Real.exp L → ∀ H : Finset ℤ,
      (∀ a ∈ H, a ≠ 0 ∧ |a| ≤ (N:ℤ)) →
      (H.card:ℝ) ≤ B*L / Real.log (Real.log ((N:ℝ)/L)) →
      δ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \ coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
        (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  classical
  let U : ℝ → ℕ := fun L => ⌊Real.exp L⌋₊
  let S : ℝ → Finset (ℕ × Finset ℤ) := fun L =>
    ((Icc ⌈L^2⌉₊ (U L)).product (((Icc (-(U L:ℤ)) (U L:ℤ)).erase 0).powerset)).filter
      (fun p => (∀ a ∈ p.2, a ≠ 0 ∧ |a| ≤ (p.1:ℤ)) ∧
        (p.2.card:ℝ) ≤ B*L / Real.log (Real.log ((p.1:ℝ)/L)))
  let score : ℝ → (ℕ × Finset ℤ) → ℝ := fun L p =>
    (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \ coveredPrimes (Real.exp L) (Real.exp (θ*L)) p.2).card:ℝ) /
      (primesInBlock (Real.exp L) (Real.exp (θ*L))).card
  have henv := large_radius_integer_envelope (fun L => Real.exp L) (by
    filter_upwards [(Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop 1,
      eventually_ge_atTop (1:ℝ)] with L he hL
    have hp : 0 < L := by linarith
    exact ⟨by simpa using (le_div_iff₀ (sq_pos_of_pos hp)).mp he,le_rfl⟩)
  have hne : ∀ᶠ L : ℝ in atTop, (S L).Nonempty := by
    filter_upwards [henv,eventually_ge_atTop (Real.exp (Real.exp 1))] with L he hL
    let N : ℕ := max ⌊Real.exp L⌋₊ ⌈L^2⌉₊
    have hlo : ⌈L^2⌉₊ ≤ N := le_max_right _ _
    have hhi : N ≤ U L := by
      dsimp [U]
      apply Nat.le_floor
      simpa only [N] using he.2.1
    have hden : 0 < Real.log (Real.log ((N:ℝ)/L)) :=
      (large_radius_double_log_le L N N hL (by simpa only [N] using he.1)
        (by simpa only [N] using he.1) (by nlinarith [show (0:ℝ) ≤ (N:ℝ) by positivity])).1
    have hL0 : 0 ≤ L := (Real.exp_pos _).le.trans hL
    refine ⟨(N,∅),?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hlo,hhi⟩, Finset.empty_mem_powerset _⟩, ?_⟩
    constructor
    · simp
    · simpa using div_nonneg (mul_nonneg hB hL0) hden.le
  have hfamily : ∀ f : ℝ → (ℕ × Finset ℤ), (∀ᶠ L : ℝ in atTop, f L ∈ S L) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, δ ≤ score L (f L) := by
    intro f hf
    let D : ℝ → ℤ := fun L => ((f L).1:ℤ)
    have hD : ∀ᶠ L : ℝ in atTop, L^2 ≤ (D L:ℝ) ∧ (D L:ℝ) ≤ Real.exp L := by
      filter_upwards [hf] with L hm
      have hn := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).1)
      have hl : L^2 ≤ ((f L).1:ℝ) := (Nat.le_ceil (L^2)).trans (by exact_mod_cast hn.1)
      have hu : ((f L).1:ℝ) ≤ Real.exp L := (by exact_mod_cast hn.2 : ((f L).1:ℝ) ≤ (U L:ℝ)) |>.trans (Nat.floor_le (Real.exp_pos L).le)
      simpa only [D,Int.cast_natCast] using And.intro hl hu
    obtain ⟨δ,hδ,hbound⟩ := full_block_uniform_from_distribution_savings
      ρ σ θ τ B hρ hgap hθ hτ hτθ hmargin hB D hD hReal4 hFull
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hf,hbound] with L hm hb
    have ha := (Finset.mem_filter.mp hm).2
    simpa only [score,D,Int.cast_natCast] using hb (f L).2 ha.1 ha.2
  obtain ⟨δ,hδ,hbound⟩ := finite_family_lower_bound_uniform atTop S score hne hfamily
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hbound] with L hb N hNl hNu H hH hbudget
  have hlo : ⌈L^2⌉₊ ≤ N := Nat.ceil_le.mpr hNl
  have hhi : N ≤ U L := Nat.le_floor hNu
  have hsub : H ⊆ (Icc (-(U L:ℤ)) (U L:ℤ)).erase 0 := by
    intro a ha
    have hbounda := (hH a ha).2.trans (by exact_mod_cast hhi : (N:ℤ) ≤ (U L:ℤ))
    exact Finset.mem_erase.mpr ⟨(hH a ha).1,Finset.mem_Icc.mpr (abs_le.mp hbounda)⟩
  have hm : (N,H) ∈ S L := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hlo,hhi⟩,
      Finset.mem_powerset.mpr hsub⟩,hH,hbudget⟩
  exact hb (N,H) hm

#print axioms large_radius_uniform_constant_of_distribution_savings
end PrimeShifts
