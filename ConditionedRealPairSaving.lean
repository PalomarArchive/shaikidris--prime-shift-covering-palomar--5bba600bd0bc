module
public import ConditionedRealWeighted
public import MomentConditionedUnified
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Real-interval analogue of the conditioned pair-saving transfer. It keeps
all qW, class-cardinality and normalization costs explicit. -/
theorem conditioned_pair_saving_of_unweighted_real (s r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℝ → Finset ℤ) (X Y : ℝ → ℝ) (K N : ℝ → ℕ)
      (P : ℝ → Finset ℕ) (z : ℝ → ℝ),
      Tendsto z atTop atTop →
      (∀ᶠ L : ℝ in atTop,
        let W := primorial (smallRadiusCutoff L)
        0 ≤ X L ∧ 1 ≤ Y L ∧ 2 ≤ K L ∧ 1 ≤ Real.log (K L) ∧ 1 ≤ z L ∧ C ≤ z L ∧
        Real.log (K L) ≤ z L ∧
        Real.log (((⌊X L⌋₊ + ⌈Y L⌉₊ + 1:ℕ):ℝ)) ≤ z L ∧ (K L:ℝ) ≤ Y L ∧
        N L*N L*W ≤ K L ∧
        (∀ p ∈ P L, p.Prime ∧ X L ≤ p ∧ (p:ℝ) ≤ X L+Y L) ∧
        (∑ q ∈ squarefreeCorrelationModuli (K L), maxReducedProgressionError (P L) (Y L) q) ≤
          Y L / (z L)^(2*(r+1)+3+⌈((2:ℝ)^s)^2⌉₊) ∧
        ((J L).card:ℝ)^s * (Nat.totient W:ℝ) ≤ (z L)^r) →
      Tendsto (fun L : ℝ => ((J L).card:ℝ)^s *
        conditionedProgressionError s (N L) (P L) (Y L) L) atTop (𝓝 0) := by
  obtain ⟨C,Cd,hC,hCd,hbound⟩ := conditioned_real_error_of_unweighted_saving s
  refine ⟨C,hC,?_⟩
  intro J X Y K N P z hz hdata
  have hinv : Tendsto (fun L : ℝ => (Real.sqrt Cd) / z L) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.sqrt Cd)).mul (tendsto_inv_atTop_zero.comp hz)
  apply squeeze_zero_norm' _ hinv
  filter_upwards [hdata] with L hd
  rcases hd with ⟨hX,hY,hK,hlog,hz1,hCz,hlogz,htop,hKY,hNK,hP,hsum,hscale⟩
  have hY0 : 0 ≤ Y L := by linarith
  have herr := conditioned_progression_error_nonneg s (N L) (P L) (Y L) L hY0
  have hW : 0 < primorial (smallRadiusCutoff L) := primorial_pos _
  have hWsf : Squarefree (primorial (smallRadiusCutoff L)) := squarefree_primorial _
  have he0 := hbound (X L) (Y L) (K L) (N L*N L) (primorial (smallRadiusCutoff L))
    (P L) (z L) (r+1) hX hY hK hlog hz1 hCz hlogz htop hKY hW hWsf hNK hP hsum
  have he : conditionedProgressionError s (N L) (P L) (Y L) L ≤
      (Nat.totient (primorial (smallRadiusCutoff L)):ℝ) * (Real.sqrt Cd / (z L)^(r+1)) := by
    simpa only [conditionedProgressionError] using he0
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) herr)]
  have hzpos : 0 < z L := by linarith
  calc
    _ ≤ ((J L).card:ℝ)^s * ((Nat.totient (primorial (smallRadiusCutoff L)):ℝ) * (Real.sqrt Cd / (z L)^(r+1))) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = (((J L).card:ℝ)^s * (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) * (Real.sqrt Cd / (z L)^(r+1)) := by ring
    _ ≤ (z L)^r * (Real.sqrt Cd / (z L)^(r+1)) :=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = Real.sqrt Cd / z L := by rw [pow_succ]; field_simp

#print axioms conditioned_pair_saving_of_unweighted_real
end PrimeShifts
