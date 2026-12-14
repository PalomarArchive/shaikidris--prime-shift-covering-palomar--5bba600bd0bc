module
public import DistributionIntegerInputs
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- The fourth power of a rounded exponential stays below a larger
exponential when the larger exponent strictly exceeds four times the first. -/
theorem integer_source_fourth_cutoff (ρ σ : ℝ) (hρ : 0 < ρ)
    (hgap : (ρ+ρ)+(ρ+ρ) < σ) :
    ∀ᶠ L : ℝ in atTop,
      (⌈Real.exp (ρ*L)⌉₊)^4 ≤ ⌈Real.exp (σ*L)⌉₊ := by
  let η : ℝ := (4*ρ+σ)/8
  have hρη : ρ < η := by dsimp [η]; linarith
  have hη : 0 < η := lt_trans hρ hρη
  have hησ : 4*η < σ := by dsimp [η]; linarith
  filter_upwards [strict_exponent_absorbs_real_log_cutoff ρ η 0 hρ hρη (by norm_num),
    eventually_ge_atTop (0:ℝ)] with L hc hL
  have hc' : ⌈Real.exp (ρ*L)⌉₊ ≤ ⌊Real.exp (η*L)⌋₊ := by simpa using hc
  have hre : ((⌈Real.exp (ρ*L)⌉₊:ℕ):ℝ) ≤ Real.exp (η*L) := by
    exact (Nat.cast_le.mpr hc').trans (Nat.floor_le (Real.exp_pos _).le)
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ ((⌈Real.exp (ρ*L)⌉₊:ℕ):ℝ)) hre 4
  have hexp : (Real.exp (η*L))^4 = Real.exp ((4*η)*L) := by
    rw [show (4:ℕ) = 2+2 by decide, pow_add, pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1 <;> ring
  rw [hexp] at hpow
  have hreal : (((⌈Real.exp (ρ*L)⌉₊)^4:ℕ):ℝ) ≤ Real.exp (σ*L) := by
    exact_mod_cast hpow.trans (Real.exp_le_exp.mpr (by nlinarith))
  exact_mod_cast hreal.trans (Nat.le_ceil _)

/-- Source supremum hypotheses imply the exact full- and half-block
cutoff bounds required by the density-one root. -/
theorem integer_source_supplies_root_cutoffs
    (θ level ρ σ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσlevel : σ < level)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < level →
      ∀ k : ℕ, ∃ B K : ℝ, 0 ≤ B ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^B⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k)) :
      (∀ k : ℕ, ∃ K : ℝ, ∀ᶠ L : ℝ in atTop,
        (∑ q ∈ (Finset.Icc 1 ⌈Real.exp (σ*L)⌉₊).filter Squarefree,
          maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) ≤
          K*(Real.exp (θ*L)/L^k)) ∧
      (∀ k : ℕ, ∃ K : ℝ, ∀ᶠ L : ℝ in atTop,
        (∑ q ∈ (Finset.Icc 1 ((⌈Real.exp (ρ*L)⌉₊)^4)).filter Squarefree,
          maxMangoldtBlockError (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) ≤
          K*((Real.exp (θ*L)/2)/L^k)) := by
  classical
  have hσ : 0 < σ := by linarith
  obtain ⟨hfull,hhalf⟩ := integer_source_gives_common_cutoff_inputs θ level hθ hθ1 hsource σ hσ hσlevel
  refine ⟨hfull,?_⟩
  intro k
  obtain ⟨K,hK⟩ := hhalf k
  refine ⟨K,?_⟩
  filter_upwards [hK,integer_source_fourth_cutoff ρ σ hρ hgap,
    integer_source_dominates_mangoldt_blocks θ hθ hθ1] with L hb hc hd
  have hsub : (Finset.Icc 1 ((⌈Real.exp (ρ*L)⌉₊)^4)).filter Squarefree ⊆
      (Finset.Icc 1 ⌈Real.exp (σ*L)⌉₊).filter Squarefree := by
    intro q hq
    obtain ⟨hmem,hqsf⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1,hqle⟩ := Finset.mem_Icc.mp hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1,hqle.trans hc⟩,hqsf⟩
  have hn (q : ℕ) : 0 ≤ maxMangoldtBlockError (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q := by
    unfold maxMangoldtBlockError
    have hh := Finset.le_sup' (f := fun a : ℕ =>
      if a < q ∧ a.Coprime q then |mangoldtBlockResidue (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q a - (Real.exp (θ*L)/2)/q.totient| else 0)
      (Finset.mem_insert_self 0 (range q))
    split_ifs at hh
    · exact (abs_nonneg _).trans hh
    · exact hh
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hn q)).trans hb

#print axioms integer_source_fourth_cutoff
#print axioms integer_source_supplies_root_cutoffs
end PrimeShifts
