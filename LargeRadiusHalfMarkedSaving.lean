module
public import LargeRadiusHalfMarkerGeometry
public import ProgressionHalfAssembled
public import MomentMarkedTotalAssembled
public import MomentFourthInterval
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Every fixed-power real-half saving yields the exact 2L-normalized
prime-error budget required by the marked moment at the four-block cutoff. -/
theorem right_half_marked_error_twoL_of_real
    (ρ σ θ τ : ℝ) (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ)
    (hθ : θ ≤ 1) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ+1/2 < τ)
    (hReal : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0)) :
    ∀ T : ℕ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxReducedProgressionError (primesInBlock (rightHalfStart θ L) (rightHalfLength θ L))
          (rightHalfLength θ L) q) ≤ (rightHalfLength θ L:ℝ)/(2*L)^T := by
  intro T
  have hN : ∀ᶠ L : ℝ in atTop, (((⌈Real.exp (ρ*L)⌉₊)^4:ℕ):ℝ) ≤ Real.exp (σ*L) := by
    filter_upwards [rounded_four_divisor_level_bounds ρ σ hρ hgap] with L h
    exact h.2.2
  have hlim := rounded_half_prime_saving_of_real_mangoldt σ θ τ hθ hτ hτθ hmargin T
    (fun L => (⌈Real.exp (ρ*L)⌉₊)^4) hN (hReal T)
  have hsmall := hlim.eventually (eventually_lt_nhds (show (0:ℝ) < 1/(2:ℝ)^T by positivity))
  have hg := rounded_right_half_geometry σ θ τ hθ hτ hτθ (fun L => (⌈Real.exp (ρ*L)⌉₊)^4) hN
  filter_upwards [hsmall,hg,eventually_ge_atTop (1:ℝ)] with L hs hd hL
  have hY : (0:ℝ) < rightHalfLength θ L := (Real.exp_pos _).trans_le hd.2.2.2
  have hLpos : (0:ℝ) < L := by linarith
  have htwo : (0:ℝ) < (2:ℝ)^T := by positivity
  have hs' : ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxReducedProgressionError (primesInBlock (rightHalfStart θ L) (rightHalfLength θ L))
          (rightHalfLength θ L) q) * L^T) / (rightHalfLength θ L:ℝ) < 1/(2:ℝ)^T := by
    convert hs using 1 <;> ring
  apply (le_div_iff₀ (pow_pos (show (0:ℝ) < 2*L by positivity) T)).2
  rw [mul_pow]
  have hh := (div_lt_div_iff₀ hY htwo).mp hs'
  nlinarith

/-- The right-half maximum progression error has a uniform pointwise
q-envelope at the four-block cutoff, with all logarithmic costs included. -/
theorem right_half_marked_max_error_envelope
    (ρ σ θ : ℝ) (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ)
    (hστ : σ < θ) (hθ : θ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      let N := ⌈Real.exp (ρ*L)⌉₊
      let X := rightHalfStart θ L
      let Y := rightHalfLength θ L
      let P := primesInBlock (X:ℝ) (Y:ℝ)
      let A := C*(Y:ℝ)*(2*L)^2
      0 < (Y:ℝ) ∧ 0 ≤ A ∧ A ≤ (Y:ℝ)*(2*L)^3 ∧
      (∀ q, 0 ≤ maxReducedProgressionError P Y q) ∧
      (∀ q ∈ squarefreeCorrelationModuli (N^4), maxReducedProgressionError P Y q ≤ A/q) ∧
      (∀ q ∈ squarefreeCorrelationModuli (N^4), ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - (Y:ℝ)/q.totient| ≤ maxReducedProgressionError P Y q) := by
  obtain ⟨C,hC,hpoint⟩ := fourth_interval_max_error_envelope
  refine ⟨C,hC,?_⟩
  filter_upwards [right_half_four_interval_geometry ρ σ θ hρ hgap hστ hθ,
    eventually_ge_atTop C,eventually_ge_atTop (1:ℝ)] with L hg hLC hL
  let N := ⌈Real.exp (ρ*L)⌉₊
  let X := rightHalfStart θ L
  let Y := rightHalfLength θ L
  let P := primesInBlock (X:ℝ) (Y:ℝ)
  obtain ⟨_,hN,hlog,hL2,hlogup,htop,hNY,hX,hYX⟩ := hg
  have hP : ∀ p ∈ P, p.Prime ∧ X ≤ p ∧ p ≤ X+Y := by
    intro p hp
    simp only [P,primesInBlock, ← Nat.cast_add,Nat.floor_natCast,Finset.mem_filter,Finset.mem_Ioc] at hp
    exact ⟨hp.2,hp.1.1.le,hp.1.2⟩
  exact hpoint (N^4) X Y P (2*L) hN hlog hL2 (by linarith) hlogup htop hNY hP

/-- Real-half savings supply the explicit off-diagonal and diagonal marked
conditions on the actual right-half interval. -/
theorem right_half_marked_conditions_of_real
    (ρ σ θ τ B : ℝ) (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ)
    (hθ : θ ≤ 1) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ+1/2 < τ) (hB : 0 ≤ B)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hD : ∀ᶠ L : ℝ in atTop, L^2 ≤ (D L:ℝ))
    (hbudget : ∀ᶠ L : ℝ in atTop,
      ((J L).card:ℝ) ≤ B*L / Real.log (Real.log ((D L:ℝ)/L)))
    (hshifts : ∀ᶠ L : ℝ in atTop,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D L ∧ (∀ a ∈ J L, |a| ≤ D L) ∧ (D L:ℝ) ≤ Real.exp L)
    (hReal : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0)) :
    ∃ C₀ C : ℝ, 0 ≤ C₀ ∧ 0 ≤ C ∧
      let N : ℝ → ℕ := fun L => ⌈Real.exp (ρ*L)⌉₊
      let P : ℝ → Finset ℕ := fun L => primesInBlock (rightHalfStart θ L) (rightHalfLength θ L)
      let Y : ℝ → ℝ := fun L => rightHalfLength θ L
      let A : ℝ → ℝ := fun L => C*(Y L)*(2*L)^2
      let E : ℝ → ℕ → ℝ := fun L => maxReducedProgressionError (P L) (Y L)
      (∀ j k, markedTotalOffConditions j k ρ C₀ J D N P Y A (fun L => 2*L) E 3) ∧
      (∀ j, markedTotalDiagConditions j ρ C₀ J D N P Y A (fun L => 2*L) E 3) := by
  have hστ : σ < θ := by linarith
  obtain ⟨C₀,hC₀,hsize⟩ := fourth_radius_shift_budgets D J B hB hD hbudget
  obtain ⟨C,hC,henv⟩ := right_half_marked_max_error_envelope ρ σ θ hρ hgap hστ hθ
  have hsaving := right_half_marked_error_twoL_of_real ρ σ θ τ hρ hgap hθ hτ hτθ hmargin hReal
  refine ⟨C₀,C,hC₀,hC,?_,?_⟩
  · intro j k
    let T := 2*(j+k+2)+3+⌈((2:ℝ)^((1+1)+(j+k)))^2⌉₊
    filter_upwards [hsize,hshifts,henv,hsaving T,
      right_half_four_interval_geometry ρ σ θ hρ hgap hστ hθ,
      rounded_four_divisor_level_bounds ρ σ hρ hgap,eventually_ge_atTop (1:ℝ)]
      with L hz hs he hv hg hn hL a ha
    obtain ⟨_,hlinear⟩ := hz
    obtain ⟨hY,hA,hAbound,hE,hEpoint,hEres⟩ := he
    obtain ⟨_,hN4,hlog4,hL2,hlogup,htop,hNY,hX,hYX⟩ := hg
    have hshift : ∀ x ∈ J L, x ≠ 0 ∧ |x| ≤ D L := by
      intro x hx
      exact ⟨hs.1 x hx,hs.2.2.1 x hx⟩
    obtain ⟨hpair,hdims,hcoords,_⟩ := marked_index_families_on_erased_list (J L) a (D L) j k ha hshift
    have herase : (((J L).erase a).card:ℝ) ≤ C₀*L := by
      have hh : (((J L).erase a).card:ℝ) ≤ (J L).card := by exact_mod_cast Finset.card_erase_le
      exact hh.trans hlinear
    have hp : ∀ p ∈ primesInBlock (rightHalfStart θ L:ℝ) (rightHalfLength θ L:ℝ),
        p.Prime ∧ (⌈Real.exp (ρ*L)⌉₊)^4 < p := by
      intro p hp
      simp only [primesInBlock, ← Nat.cast_add,Nat.floor_natCast,Finset.mem_filter,Finset.mem_Ioc] at hp
      exact ⟨hp.2,lt_of_le_of_lt (hNY.trans hYX) hp.1.1⟩
    refine ⟨hpair,hdims,herase,by linarith,hs.2.1,hs.2.2.2,hcoords,hn.2.1,
      hN4,hlog4,hY,by linarith,hlogup,hA,hAbound,hE,hEpoint,?_,hp,hEres⟩
    exact hv
  · intro j
    let T := 2*(j+2)+3+⌈((2:ℝ)^((1+1)+(j+j)))^2⌉₊
    filter_upwards [hsize,hshifts,henv,hsaving T,
      right_half_four_interval_geometry ρ σ θ hρ hgap hστ hθ,
      rounded_four_divisor_level_bounds ρ σ hρ hgap,eventually_ge_atTop (1:ℝ)]
      with L hz hs he hv hg hn hL a ha
    obtain ⟨_,hlinear⟩ := hz
    obtain ⟨hY,hA,hAbound,hE,hEpoint,hEres⟩ := he
    obtain ⟨_,hN4,hlog4,hL2,hlogup,htop,hNY,hX,hYX⟩ := hg
    have hshift : ∀ x ∈ J L, x ≠ 0 ∧ |x| ≤ D L := by
      intro x hx
      exact ⟨hs.1 x hx,hs.2.2.1 x hx⟩
    have hcoords := marked_diagonal_subsets_admissible (J L) a (D L) j ha hshift
    have herase : (((J L).erase a).card:ℝ) ≤ C₀*L := by
      have hh : (((J L).erase a).card:ℝ) ≤ (J L).card := by exact_mod_cast Finset.card_erase_le
      exact hh.trans hlinear
    have hp : ∀ p ∈ primesInBlock (rightHalfStart θ L:ℝ) (rightHalfLength θ L:ℝ),
        p.Prime ∧ (⌈Real.exp (ρ*L)⌉₊)^4 < p := by
      intro p hp
      simp only [primesInBlock, ← Nat.cast_add,Nat.floor_natCast,Finset.mem_filter,Finset.mem_Ioc] at hp
      exact ⟨hp.2,lt_of_le_of_lt (hNY.trans hYX) hp.1.1⟩
    refine ⟨herase,by linarith,hs.2.1,hs.2.2.2,hcoords,hn.2.1,
      hN4,hlog4,hY,by linarith,hlogup,hA,hAbound,hE,hEpoint,?_,hp,hEres⟩
    exact hv

#print axioms right_half_marked_conditions_of_real
#print axioms right_half_marked_max_error_envelope
#print axioms right_half_marked_error_twoL_of_real
end PrimeShifts
