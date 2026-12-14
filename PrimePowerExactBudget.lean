module
public import PrimeShiftsManuscriptSourceRoot
public import PrimeSourceExactFloorBudget

@[expose] public section

namespace PrimeShifts

open Filter Finset
open scoped Topology

/-- The missed fraction with targets allowed outside the source block. -/
noncomputable def externalMissFraction (X Y : ℝ) (H : Finset ℤ) : ℝ :=
  (((primesInBlock X Y) \ coveredPrimes X Y H).card : ℝ) / (primesInBlock X Y).card

private theorem compositeTarget_fraction_le_externalMiss (X Y : ℝ) (H : Finset ℤ) :
    ((compositeTargetSources (primesInBlock X Y) H).card : ℝ) / (primesInBlock X Y).card ≤
      externalMissFraction X Y H := by
  classical
  have hsub : compositeTargetSources (primesInBlock X Y) H ⊆
      primesInBlock X Y \ coveredPrimes X Y H := by
    intro p hp
    obtain ⟨hpP, hpAll⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨hpP, ?_⟩
    intro hc
    obtain ⟨_, j, hj, _, hprime⟩ := mem_filter.mp hc
    exact (hpAll j hj).2 hprime
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (Nat.cast_nonneg _)

private theorem externalMissFraction_le_inBlock (X Y : ℝ) (H : Finset ℤ) :
    externalMissFraction X Y H ≤ inBlockMissFraction X Y H := by
  classical
  have hcov : coveredPrimesInBlock X Y H ⊆ coveredPrimes X Y H := by
    intro p hp
    obtain ⟨hpP, j, hj, q, hqP, hq⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpP, j, hj, by rw [hq]; positivity,
      by simpa [hq] using (mem_filter.mp hqP).2⟩
  have hsub : primesInBlock X Y \ coveredPrimes X Y H ⊆
      primesInBlock X Y \ coveredPrimesInBlock X Y H := by
    intro p hp
    obtain ⟨hP, hmiss⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨hP, fun h => hmiss (hcov h)⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (Nat.cast_nonneg _)

/-- The common output of the source-level argument. -/
def BlockDensityAndObstructions (θ : ℝ) : Prop :=
    (∀ (D B : ℝ → ℝ),
      (∀ᶠ x : ℝ in atTop, 1 ≤ D x) → (∀ᶠ x : ℝ in atTop, D x ≤ x) →
      ((∃ H : ℝ → Finset ℤ,
        (∀ᶠ x : ℝ in atTop, AdmissibleShifts (D x) (H x) ∧
          (∀ h ∈ H x, 0 < h) ∧ ((H x).card : ℝ) ≤ B x) ∧
        Tendsto (fun x : ℝ => inBlockMissFraction x (x ^ θ) (H x)) atTop (𝓝 0)) ↔
      Tendsto (fun x : ℝ => D x / Real.log x) atTop atTop ∧
        Tendsto (fun x : ℝ => B x * Real.log (Real.log (D x / Real.log x)) / Real.log x) atTop atTop)) ∧
    (∀ (D B : ℝ → ℝ),
      (∀ᶠ x : ℝ in atTop, 1 ≤ D x) → (∀ᶠ x : ℝ in atTop, D x ≤ x) →
      ((∃ H : ℝ → Finset ℤ,
        (∀ᶠ x : ℝ in atTop, AdmissibleShifts (D x) (H x) ∧ ((H x).card : ℝ) ≤ B x) ∧
        Tendsto (fun x : ℝ => inBlockMissFraction x (x ^ θ) (H x)) atTop (𝓝 0)) ↔
      Tendsto (fun x : ℝ => D x / Real.log x) atTop atTop ∧
        Tendsto (fun x : ℝ => B x * Real.log (Real.log (D x / Real.log x)) / Real.log x) atTop atTop)) ∧
    (∀ (C : ℝ), 0 ≤ C → ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℝ → ℝ),
      Tendsto (fun L : ℝ => d L/L) atTop atTop →
      (∀ᶠ L : ℝ in atTop, d L ≤ Real.exp L) →
      ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
        AdmissibleShifts (d L) H →
        (H.card:ℝ) * Real.log (Real.log (d L/L)) / L ≤ C →
        δ ≤ ((compositeTargetSources (primesInBlock (Real.exp L) (Real.exp (θ*L))) H).card:ℝ) /
          (primesInBlock (Real.exp L) (Real.exp (θ*L))).card) ∧
    (∀ (B : ℝ), 0 < B → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ L : ℝ in atTop, ∀ R : ℝ, 1 ≤ R → R/L ≤ B → ∀ H : Finset ℤ,
        AdmissibleShifts R H →
        δ ≤ ((compositeTargetSources (primesInBlock (Real.exp L) (Real.exp (θ*L))) H).card:ℝ) /
          (primesInBlock (Real.exp L) (Real.exp (θ*L))).card)

private theorem power_composite_normalized_budget {θ : ℝ} (hblock : BlockDensityAndObstructions θ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : ℝ → ℝ),
      Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop →
      (∀ᶠ X : ℝ in atTop, D X ≤ X) →
      ∀ᶠ X : ℝ in atTop, ∀ H : Finset ℤ,
        AdmissibleShifts (D X) H →
        (H.card : ℝ) * Real.log (Real.log (D X / Real.log X)) / Real.log X ≤ C →
        δ ≤ ((compositeTargetSources (primesInBlock X (X^θ)) H).card : ℝ) / (primesInBlock X (X^θ)).card := by
  obtain ⟨δ, hδ, hbound⟩ := hblock.2.2.1 C hC
  refine ⟨δ, hδ, ?_⟩
  intro D hD hcap
  let d := fun L : ℝ => D (Real.exp L)
  have hd : Tendsto (fun L : ℝ => d L / L) atTop atTop := by
    apply (hD.comp Real.tendsto_exp_atTop).congr
    intro L
    change D (Real.exp L) / Real.log (Real.exp L) = D (Real.exp L) / L
    rw [Real.log_exp]
  have hdCap : ∀ᶠ L : ℝ in atTop, d L ≤ Real.exp L := Real.tendsto_exp_atTop.eventually hcap
  filter_upwards [Real.tendsto_log_atTop.eventually (hbound d hd hdCap),
    eventually_gt_atTop (0 : ℝ)] with X hX hpos
  have he : Real.exp (θ * Real.log X) = X^θ := by rw [Real.rpow_def_of_pos hpos,mul_comm]
  simpa only [he, d, Real.exp_log hpos] using hX

private theorem power_composite_bounded_radius {θ : ℝ} (hblock : BlockDensityAndObstructions θ) (M : ℝ) (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ X : ℝ in atTop, ∀ D : ℝ, 1 ≤ D → D / Real.log X ≤ M → ∀ H : Finset ℤ,
        AdmissibleShifts D H →
        δ ≤ ((compositeTargetSources (primesInBlock X (X^θ)) H).card : ℝ) / (primesInBlock X (X^θ)).card := by
  obtain ⟨δ, hδ, hbound⟩ := hblock.2.2.2 M hM
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually hbound, eventually_gt_atTop (0 : ℝ)]
    with X hX hpos
  have he : Real.exp (θ * Real.log X) = X^θ := by rw [Real.rpow_def_of_pos hpos,mul_comm]
  simpa only [he, Real.exp_log hpos] using hX

/-- The power-block case of (3.1) with the paper's integer floor. The missed
fraction constant is chosen before the divergent radius and the signed list. -/
theorem power_adaptive_composite_floor_budget {θ : ℝ} (hblock : BlockDensityAndObstructions θ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : ℝ → ℝ,
      Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop →
      (∀ᶠ X : ℝ in atTop, D X ≤ X) →
      ∀ᶠ X : ℝ in atTop, ∀ H : Finset ℤ,
        AdmissibleShifts (D X) H →
        H.card ≤ ⌊C * Real.log X / Real.log (Real.log (D X / Real.log X))⌋₊ →
        δ * ((primesInBlock X (X^θ)).card : ℝ) ≤
          (compositeTargetSources (primesInBlock X (X^θ)) H).card := by
  obtain ⟨δ, hδ, hbound⟩ := power_composite_normalized_budget hblock C hC
  refine ⟨δ, hδ, ?_⟩
  intro D hD hcap
  have hg := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hD
  filter_upwards [hbound D hD hcap, hg.eventually_gt_atTop 0, eventually_gt_atTop (1 : ℝ)]
    with X hX hgX hXOne H hH hc
  have hnorm := floor_shift_budget_implies_normalized (Real.log X) C _
    (Real.log_pos hXOne) hC hgX H.card hc
  by_cases hp : (primesInBlock X (X^θ)).card = 0
  · simp [hp]
  · exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))).mp (hX H hH hnorm)

/-- On power-length blocks, the whole signed list at bounded radius misses a
fixed positive fraction even when targets may be outside the block. -/
theorem power_external_miss_bounded_radius {θ : ℝ} (hblock : BlockDensityAndObstructions θ) (M : ℝ) (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ X : ℝ in atTop, ∀ D : ℝ, 1 ≤ D → D / Real.log X ≤ M → ∀ H : Finset ℤ,
        AdmissibleShifts D H → δ ≤ externalMissFraction X (X^θ) H := by
  obtain ⟨δ, hδ, hbound⟩ := power_composite_bounded_radius hblock M hM
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hbound] with X hX D hD hratio H hH
  exact (hX D hD hratio H hH).trans (compositeTarget_fraction_le_externalMiss X (X^θ) H)

private theorem tendsto_atTop_from_external_obstructions {f m : ℝ → ℝ}
    (hmiss : Tendsto m atTop (𝓝 0))
    (hobs : ∀ C : ℝ, 0 < C → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ X : ℝ in atTop, f X ≤ C → δ ≤ m X) :
    Tendsto f atTop atTop := by
  refine tendsto_atTop.2 fun c => ?_
  obtain ⟨δ, hδ, hbound⟩ := hobs (max c 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  filter_upwards [hbound, hmiss.eventually (Iio_mem_nhds hδ)] with X hX hsmall
  by_contra! hlt
  exact (not_lt_of_ge (hX (hlt.le.trans (le_max_left _ _)))) hsmall

/-- The sharp power-block budget criterion for signed lists chosen separately
on each block, with targets tested even when they leave the block. -/
theorem power_external_density_one_iff {θ : ℝ} (hblock : BlockDensityAndObstructions θ) (D B : ℝ → ℝ)
    (hD : ∀ᶠ X : ℝ in atTop, 1 ≤ D X) (hcap : ∀ᶠ X : ℝ in atTop, D X ≤ X) :
    ((∃ H : ℝ → Finset ℤ,
      (∀ᶠ X : ℝ in atTop, AdmissibleShifts (D X) (H X) ∧ ((H X).card : ℝ) ≤ B X) ∧
      Tendsto (fun X : ℝ => externalMissFraction X (X^θ) (H X)) atTop (𝓝 0)) ↔
      Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop ∧
        Tendsto (fun X : ℝ => B X * Real.log (Real.log (D X / Real.log X)) / Real.log X) atTop atTop) := by
  constructor
  · rintro ⟨H, hH, hmiss⟩
    have hd : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop := by
      apply tendsto_atTop_from_external_obstructions hmiss
      intro C hC
      obtain ⟨δ, hδ, hbound⟩ := power_external_miss_bounded_radius hblock C hC
      refine ⟨δ, hδ, ?_⟩
      filter_upwards [hbound, hD, hH] with X hX hDX hHX hratio
      exact hX (D X) hDX hratio (H X) hHX.1
    refine ⟨hd, tendsto_atTop_from_external_obstructions hmiss ?_⟩
    intro C hC
    obtain ⟨δ, hδ, hbound⟩ := power_composite_normalized_budget hblock C hC.le
    have hg := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hd
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hbound D hd hcap, hH, hg.eventually_ge_atTop 0,
      eventually_gt_atTop (1 : ℝ)] with X hX hHX hgX hXOne hratio
    have hnorm : ((H X).card : ℝ) * Real.log (Real.log (D X / Real.log X)) / Real.log X ≤ C := by
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hHX.2 hgX)
        (Real.log_pos hXOne).le).trans hratio
    exact (hX (H X) hHX.1 hnorm).trans (compositeTarget_fraction_le_externalMiss X (X^θ) (H X))
  · intro hdiv
    obtain ⟨H, hH, hmiss⟩ := (hblock.1 D B hD hcap).2 hdiv
    refine ⟨H, hH.mono (fun _ h => ⟨h.1, h.2.2⟩), ?_⟩
    exact squeeze_zero' (Eventually.of_forall fun X =>
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Eventually.of_forall fun X => externalMissFraction_le_inBlock X (X^θ) (H X)) hmiss


/-- The same criterion with strictly positive shifts and targets inside
the prescribed block. -/
theorem power_positive_internal_density_one_iff {θ : ℝ} (hblock : BlockDensityAndObstructions θ) (D B : ℝ → ℝ)
    (hD : ∀ᶠ X : ℝ in atTop, 1 ≤ D X) (hcap : ∀ᶠ X : ℝ in atTop, D X ≤ X) :
    ((∃ H : ℝ → Finset ℤ,
      (∀ᶠ X : ℝ in atTop, AdmissibleShifts (D X) (H X) ∧ (∀ j ∈ H X, 0 < j) ∧
        ((H X).card : ℝ) ≤ B X) ∧
      Tendsto (fun X : ℝ => inBlockMissFraction X (X^θ) (H X)) atTop (𝓝 0)) ↔
      Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop ∧
        Tendsto (fun X : ℝ => B X * Real.log (Real.log (D X / Real.log X)) / Real.log X) atTop atTop) := by
  exact hblock.1 D B hD hcap

end PrimeShifts
