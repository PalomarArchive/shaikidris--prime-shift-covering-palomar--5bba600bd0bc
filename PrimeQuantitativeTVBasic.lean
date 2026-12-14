module
public import PrimeShifts.ChallengeDefs
public import PartnerPoissonLimit
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-! # Total variation from the relative Poisson cells -/

namespace PrimeShifts

open Finset Real Filter
open scoped Topology BigOperators

private theorem partner_poisson_mass_nonneg {v : ℝ} (hv : 0 ≤ v) (j : ℕ) :
    0 ≤ partnerPoissonMass v j := by unfold partnerPoissonMass; positivity

private theorem partner_poisson_mass_pos {v : ℝ} (hv : 0 < v) (j : ℕ) :
    0 < partnerPoissonMass v j := by unfold partnerPoissonMass; positivity

private theorem partner_poisson_hasSum (v : ℝ) : HasSum (partnerPoissonMass v) 1 := by
  have hh := (NormedSpace.expSeries_div_hasSum_exp v).mul_left (exp (-v))
  have hEq : exp (-v) * NormedSpace.exp v = 1 := by
    rw [← Real.exp_eq_exp_ℝ,← exp_add,neg_add_cancel,exp_zero]
  rw [hEq] at hh
  exact hh.congr_fun (fun j => by simp only [partnerPoissonMass, mul_div_assoc])

private theorem partner_empirical_nonneg (P H : Finset ℕ) (j : ℕ) :
    0 ≤ partnerEmpiricalMass P H j := by unfold partnerEmpiricalMass; positivity

private theorem partner_empirical_outside (P H : Finset ℕ) (j : ℕ) (hj : j ∉ range (H.card+1)) :
    partnerEmpiricalMass P H j = 0 := by
  have hgt : H.card < j := by simpa [Nat.lt_succ_iff] using hj
  have h : P.filter (fun p => (H.filter fun h => p+h ∈ P).card = j) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    have he := (mem_filter.mp hp).2
    exact hgt.not_ge (he ▸ card_le_card (filter_subset _ _))
  simp [partnerEmpiricalMass,h]

private theorem partner_empirical_hasSum (P H : Finset ℕ) (hP : 0 < P.card) :
    HasSum (partnerEmpiricalMass P H) 1 := by
  let I := range (H.card+1)
  let f (p : ℕ) := (H.filter fun h => p+h ∈ P).card
  have hmaps : Set.MapsTo f ↑P ↑I := by
    intro p _
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (filter_subset _ _)))
  have hcard := card_eq_sum_card_fiberwise hmaps
  have hs : Summable (partnerEmpiricalMass P H) :=
    summable_of_ne_finset_zero (s := I) (fun j hj => partner_empirical_outside P H j hj)
  have he := hs.hasSum
  rw [tsum_eq_sum (s := I) (fun j hj => partner_empirical_outside P H j hj)] at he
  have heq : ∑ j ∈ I, partnerEmpiricalMass P H j = 1 := by
    unfold partnerEmpiricalMass
    rw [← sum_div, ← Nat.cast_sum]
    change (↑(∑ j ∈ I, (P.filter (fun p => f p = j)).card):ℝ)/P.card = 1
    rw [← hcard,div_self (Nat.cast_pos.mpr hP).ne']
  rwa [heq] at he

private theorem partner_overlap_summable (P H : Finset ℕ) {v : ℝ} (hv : 0 ≤ v) :
    Summable (fun j => min (partnerEmpiricalMass P H j) (partnerPoissonMass v j)) := by
  apply summable_of_ne_finset_zero (s := range (H.card+1))
  intro j hj
  rw [partner_empirical_outside P H j hj, min_eq_left (partner_poisson_mass_nonneg hv j)]

/-- The overlap formula for the same total variation distance. -/
theorem partner_total_variation_eq_overlap (P H : Finset ℕ) {v : ℝ} (hP : 0 < P.card) (hv : 0 ≤ v) :
    partnerTotalVariation P H v = 1 - ∑' j, min (partnerEmpiricalMass P H j) (partnerPoissonMass v j) := by
  let m (j : ℕ) := min (partnerEmpiricalMass P H j) (partnerPoissonMass v j)
  have hs := ((partner_empirical_hasSum P H hP).add (partner_poisson_hasSum v)).sub
    ((partner_overlap_summable P H hv).hasSum.mul_left 2)
  have hCongr (j : ℕ) : partnerEmpiricalMass P H j + partnerPoissonMass v j -
      2*min (partnerEmpiricalMass P H j) (partnerPoissonMass v j) =
      |partnerEmpiricalMass P H j - partnerPoissonMass v j| := by
    rcases le_total (partnerEmpiricalMass P H j) (partnerPoissonMass v j) with hh | hh
    · rw [min_eq_left hh,abs_of_nonpos (sub_nonpos.mpr hh)]
      ring
    · rw [min_eq_right hh,abs_of_nonneg (sub_nonneg.mpr hh)]
      ring
  have ha : HasSum (fun j => |partnerEmpiricalMass P H j - partnerPoissonMass v j|)
      (2-2*(∑' j, m j)) := by
    simpa only [one_add_one_eq_two,m] using hs.congr_fun (fun j => (hCongr j).symm)
  unfold partnerTotalVariation
  rw [ha.tsum_eq]
  ring

/-- Relative cell errors on a finite truncation cost at most the relative
tolerance plus the Poisson mass outside the truncation. -/
theorem partner_total_variation_le_tail (P H I : Finset ℕ) {v u : ℝ} (hP : 0 < P.card)
    (hv : 0 < v) (hu : 0 ≤ u)
    (hCell : ∀ j ∈ I, |partnerEmpiricalMass P H j/partnerPoissonMass v j-1| ≤ u) :
    partnerTotalVariation P H v ≤ u + (1-∑ j ∈ I, partnerPoissonMass v j) := by
  let m (j : ℕ) := min (partnerEmpiricalMass P H j) (partnerPoissonMass v j)
  have hs : ∑ j ∈ I, partnerPoissonMass v j ≤ 1 := by
    have h := (partner_poisson_hasSum v).summable.sum_le_tsum I (fun j _ => partner_poisson_mass_nonneg hv.le j)
    rwa [(partner_poisson_hasSum v).tsum_eq] at h
  have hm : (1-u)*(∑ j ∈ I, partnerPoissonMass v j) ≤ ∑' j, m j := by
    rw [mul_sum]
    apply le_trans (sum_le_sum fun j hj => ?_) ((partner_overlap_summable P H hv.le).sum_le_tsum I
      (fun j _ => le_min (partner_empirical_nonneg P H j) (partner_poisson_mass_nonneg hv.le j)))
    have hP₀ := partner_poisson_mass_pos hv j
    have h := (abs_le.mp (hCell j hj)).1
    apply le_min
    · exact (le_div_iff₀ hP₀).mp (by linarith only [h])
    · exact mul_le_of_le_one_left hP₀.le (by linarith)
  rw [partner_total_variation_eq_overlap P H hP hv.le]
  linarith only [hm,mul_le_mul_of_nonneg_left hs hu]

private theorem partner_poisson_doubling (v : ℝ) (j : ℕ) :
    partnerPoissonMass v j = exp (v-(j:ℝ)*log 2)*partnerPoissonMass (2*v) j := by
  have hpow : exp ((j:ℝ)*log 2) = (2:ℝ)^j := by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
  have hexp : exp v * exp (-(2*v)) = exp (-v) := by rw [← exp_add]; congr 1; ring
  unfold partnerPoissonMass
  rw [exp_sub,hpow,mul_pow]
  calc
    _ = (exp v*exp (-(2*v)))*v^j/j.factorial := by rw [hexp]
    _ = _ := by field_simp

/-- A Chernoff bound valid uniformly in the actual intensity and cutoff.
Using the Poisson law at intensity `2v` avoids any moment premise. -/
theorem partner_poisson_tail_le_exponential {v C : ℝ} (hv : 0 < v) (_hC : 0 ≤ C) :
    1 - ∑ j ∈ partnerFrequencies C v, partnerPoissonMass v j ≤ exp ((1-C*log 2)*v) := by
  let I := partnerFrequencies C v
  let p := partnerPoissonMass v
  let f (j : ℕ) := if j ∈ I then p j else 0
  let g (j : ℕ) := if j ∈ I then 0 else p j
  let d := exp ((1-C*log 2)*v)
  have hOut (j : ℕ) (hj : j ∉ I) : f j = 0 := by simp [f,hj]
  have hF : Summable f := summable_of_ne_finset_zero (s := I) hOut
  have hFs := hF.hasSum
  rw [tsum_eq_sum (s := I) hOut] at hFs
  have hsum : ∑ j ∈ I, f j = ∑ j ∈ I,p j := sum_congr rfl (fun j hj => by simp [f,hj])
  rw [hsum] at hFs
  have hg : HasSum g (1-∑ j ∈ I,p j) := by
    apply HasSum.congr_fun ((partner_poisson_hasSum v).sub hFs)
    intro j
    by_cases hj : j ∈ I <;> simp [g,f,p,hj]
  have hd := (partner_poisson_hasSum (2*v)).mul_left d
  have hCompare (j : ℕ) : g j ≤ d*partnerPoissonMass (2*v) j := by
    by_cases hj : j ∈ I
    · have hh : 0 ≤ d*partnerPoissonMass (2*v) j :=
        mul_nonneg (exp_pos _).le (partner_poisson_mass_nonneg (by positivity) j)
      simpa [g,hj] using hh
    have hj' : C*v < (j:ℝ) := by
      have h := Nat.lt_floor_add_one (C*v)
      have h₁ : ⌊C*v⌋₊+1 ≤ j := Nat.le_of_not_gt (by simpa [I,partnerFrequencies] using hj)
      exact h.trans_le (by exact_mod_cast h₁)
    simp only [g,hj,ite_false,p]
    rw [partner_poisson_doubling]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (partner_poisson_mass_nonneg (by positivity) j)
    linarith only [mul_le_mul_of_nonneg_right hj'.le (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  have h := hg.summable.tsum_le_tsum hCompare hd.summable
  rwa [hg.tsum_eq,hd.tsum_eq,mul_one] at h

/-- Uniform probability that the common list exceeds the stated total
variation tolerance. The sampling space is the actual finite family of
`K`-element subsets of the shift pool. -/
noncomputable def commonListTVFailure (P s : Finset ℕ) (K : ℕ) (v z : ℝ) : ℝ :=
  (((s.powersetCard K).filter fun H => z < partnerTotalVariation P H v).card:ℝ)/
    (s.powersetCard K).card

private theorem partner_relative_cell_eq (P s H : Finset ℕ) (K j : ℕ) {v : ℝ}
    (hH : H ∈ s.powersetCard K) :
    partnerEmpiricalMass P H j/partnerPoissonMass v j =
      partnerCell P (partnerSubsetEvent P s K j) H/poissonTarget P.card v j := by
  have he : partnerCell P (partnerSubsetEvent P s K j) H =
      ((P.filter fun p => (H.filter fun h => p+h ∈ P).card = j).card:ℝ) := by
    unfold partnerCell partnerSubsetEvent
    simp [hH]
  rw [he]
  unfold partnerEmpiricalMass partnerPoissonMass poissonTarget
  rw [div_div]

/-- Relative failure at tolerance `u` dominates TV failure at tolerance
`u` plus the actual Poisson tail beyond the relative frequency range. -/
theorem common_list_tv_failure_le_relative (P s : Finset ℕ) (K : ℕ) {C v u z : ℝ}
    (hP : 0 < P.card) (hv : 0 < v) (hu : 0 ≤ u)
    (hTail : u + (1-∑ j ∈ partnerFrequencies C v, partnerPoissonMass v j) ≤ z) :
    commonListTVFailure P s K v z ≤ partnerFailure P s K C v u := by
  unfold commonListTVFailure partnerFailure
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro H hH
  obtain ⟨hH,hTV⟩ := mem_filter.mp hH
  by_contra hBad
  have hCell : ∀ j ∈ partnerFrequencies C v,
      |partnerEmpiricalMass P H j/partnerPoissonMass v j-1| ≤ u := by
    intro j hj
    rw [partner_relative_cell_eq P s H K j hH]
    by_contra! hu'
    exact hBad (mem_filter.mpr ⟨hH,j,hj,hu'⟩)
  exact hTV.not_ge ((partner_total_variation_le_tail P H _ hP hv hu hCell).trans hTail)

private theorem partner_tv_tendsto_of_relative {ι : Type*} {l : Filter ι}
    (P s : ι → Finset ℕ) (K : ι → ℕ) (v : ι → ℝ) (C : ℝ) {z : ℝ} (hz : 0 < z)
    (hP : ∀ᶠ x in l, 0 < (P x).card) (hv : ∀ᶠ x in l, 0 < v x)
    (hTail : ∀ᶠ x in l, 1-∑ j ∈ partnerFrequencies C (v x), partnerPoissonMass (v x) j ≤ z/2)
    (hLaw : Tendsto (fun x => partnerFailure (P x) (s x) (K x) C (v x) (z/2)) l (𝓝 0)) :
    Tendsto (fun x => commonListTVFailure (P x) (s x) (K x) (v x) z) l (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun x => by unfold commonListTVFailure; positivity) ?_ hLaw
  filter_upwards [hP,hv,hTail] with x hp hv htail
  exact common_list_tv_failure_le_relative _ _ _ hp hv (by positivity) (by linarith only [htail])

/-- For a family admitting the relative law at every fixed frequency cutoff,
the common-list histogram converges to Poisson in total variation. -/
theorem partner_tv_tendsto_of_relative_all_cutoffs {ι : Type*} {l : Filter ι}
    (P s : ι → Finset ℕ) (K : ι → ℕ) (v : ι → ℝ) (hv : ∀ᶠ x in l, 1 ≤ v x)
    (hLaw : ∀ C : ℝ, 1 ≤ C → (∀ᶠ x in l, 0 < (P x).card) ∧
      ∀ z : ℝ, 0 < z → Tendsto (fun x => partnerFailure (P x) (s x) (K x) C (v x) z) l (𝓝 0)) :
    ∀ z : ℝ, 0 < z → Tendsto (fun x => commonListTVFailure (P x) (s x) (K x) (v x) z) l (𝓝 0) := by
  intro z hz
  let C := max 2 ((1-log (z/2))/log 2)
  have hz₀ : 0 < z/2 := by positivity
  have hlog₂ : 0 < log 2 := log_pos (by norm_num)
  have hC₂ : 2 ≤ C := le_max_left _ _
  have hC : 1 ≤ C := by linarith
  obtain ⟨hP, hLaw⟩ := hLaw C hC
  have ht : 1-C*log 2 ≤ log (z/2) := by
    have h := (div_le_iff₀ hlog₂).mp (le_max_right 2 ((1-log (z/2))/log 2))
    linarith only [h]
  have hs : 1-C*log 2 ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_right hC₂ hlog₂.le,log_two_gt_d9]
  apply partner_tv_tendsto_of_relative (C := C) _ _ _ _ hz hP
    (hv.mono (fun _ h => zero_lt_one.trans_le h)) _ (hLaw (z/2) hz₀)
  filter_upwards [hv] with x hx
  refine (partner_poisson_tail_le_exponential (zero_lt_one.trans_le hx) (by linarith)).trans ?_
  rw [← exp_log hz₀]
  have hh : (1-C*log 2)*v x ≤ 1-C*log 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonpos_left hx hs
  exact exp_le_exp.mpr (hh.trans ht)

/-- When the intensity tends to infinity, the relative law through twice
that intensity controls the total variation of the same common-list draws. -/
theorem partner_tv_tendsto_of_relative_at_two {ι : Type*} {l : Filter ι}
    (P s : ι → Finset ℕ) (K : ι → ℕ) (v : ι → ℝ) (hv : Tendsto v l atTop)
    (hP : ∀ᶠ x in l, 0 < (P x).card)
    (hLaw : ∀ z : ℝ, 0 < z →
      Tendsto (fun x => partnerFailure (P x) (s x) (K x) 2 (v x) z) l (𝓝 0)) :
    ∀ z : ℝ, 0 < z → Tendsto (fun x => commonListTVFailure (P x) (s x) (K x) (v x) z) l (𝓝 0) := by
  intro z hz
  have hz₀ : 0 < z/2 := by positivity
  have hlog₂ : 0 < 2*log 2-1 := by linarith [log_two_gt_d9]
  apply partner_tv_tendsto_of_relative (C := 2) _ _ _ _ hz hP
    (hv.eventually_gt_atTop 0) _ (hLaw (z/2) hz₀)
  filter_upwards [hv.eventually_gt_atTop (0:ℝ),hv.eventually_ge_atTop (-(log (z/2))/(2*log 2-1))]
    with x hv h
  refine (partner_poisson_tail_le_exponential hv (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← exp_log hz₀]
  exact exp_le_exp.mpr (by linarith only [(div_le_iff₀ hlog₂).mp h])

end PrimeShifts
