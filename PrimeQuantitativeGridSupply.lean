module
public import PrimeQuantitativeProgressions
public import PartnerWindowDecay

@[expose] public section

/-! # The clipped prime-window mean square and exponential coverage -/

namespace PrimeShifts

open Finset Filter Real
open scoped Topology

/-- A power of the logarithm in the exceptional-source charge is absorbed
by the quantitative decay. This bridge uses the actual clipped integer
windows, including those at the right endpoint. -/
theorem quantitative_grid_good_sources (β a B : ℝ) (hβ : 0 < β) (ha : 0 < a)
    (hB : 0 ≤ B) :
    ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, 1 ≤ v → v ≤ (a/2)*partnerIntensityMax X →
      ∀ w : ℕ, 0 < w → (w:ℝ) ≤ X → (w:ℝ) ≤ exp (log X*(β/2)) →
        partnerTrimmedEnergy X β w ≤ B*((w.totient:ℝ)*X^(3/4:ℝ))*
          exp (-(a*partnerDecayScale X v)) →
        let P := partnerBlock X
        let S := partnerProgressionPool X β w
        let b := partnerBaseRate (log X) w
        let G := partnerAccurate P S (log X) b
        0 < (P.card:ℝ) ∧ 0 < S.card ∧ 0 < w ∧ G ⊆ P ∧
          ((P \ G).card:ℝ) ≤ (P.card:ℝ)*(exp (-v)/2) ∧
          ∀ p ∈ G, (1-2/log X)*b ≤ partnerRate P S p := by
  filter_upwards [partner_window_decay a 1 ha (by norm_num),partner_pool_capacity β hβ,
    eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop (max 2 (64*B)))]
    with X hDecay hPool hx hL v hv hRange w hw₀ hwX hwβ hEnergy
  let L := log X
  let Y := X^(3/4:ℝ)
  have hx₀ := zero_lt_one.trans hx
  have hL₂ : 2 ≤ L := (le_max_left _ _).trans hL
  have hL₀ : 0 < L := by linarith
  have hM : 0 < (partnerProgressionPool X β w).card := Nat.cast_pos.mp
    ((show 0 < 4*L^4 by positivity).trans_le (hPool w hw₀ hwβ))
  have hMd : 0 < ⌊X^β⌋₊/w := by simpa only [partnerProgressionPool_card X β w hw₀] using hM
  let F := (w.totient:ℝ)*Y
  have hF : 0 ≤ F := by dsimp [F,Y]; positivity
  have hPower : L^4 * exp (-(a*partnerDecayScale X v)) ≤ exp (-v) := by
    have hr : v ≤ a/(2*(1:ℝ))*partnerIntensityMax X := by simpa using hRange
    simpa only [one_mul] using hDecay v hv hr
  have hcoeff : 4*B*L^3 ≤ (1/16:ℝ)*L^4 := by
    have hh : 64*B ≤ L := (le_max_right _ _).trans hL
    nlinarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ L^3)]
  have hBudget : partnerBlockMisses X β w * L ≤ (1/16:ℝ)*(F*exp (-v)) := by
    have hh := partner_window_misses_le X β w hL₀
    calc
      _ ≤ (4*L^2 * (B*F*exp (-(a*partnerDecayScale X v)))) * L :=
        mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left hEnergy (by positivity))) hL₀.le
      _ = (4*B*L^3)*exp (-(a*partnerDecayScale X v))*F := by ring
      _ ≤ ((1/16:ℝ)*L^4)*exp (-(a*partnerDecayScale X v))*F :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (exp_pos _).le) hF
      _ ≤ ((1/16:ℝ)*exp (-v))*F := by
        rw [mul_assoc (1/16:ℝ)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPower (by norm_num)) hF
      _ = (1/16:ℝ)*(F*exp (-v)) := by ring
  have hBudget' : partnerBlockMisses X β w * L ≤ (1/16:ℝ)*
      ((w.totient:ℝ)*X^(3/4:ℝ)*exp (-((1+(1:ℝ)*log 1)*v))) := by
    simpa [F,Y] using hBudget
  obtain ⟨hP,hGood⟩ := partner_supply_and_rates X β 1 v (1/16) w hx.le hL₂ hw₀ hwX hMd
    le_rfl hv (by norm_num) (by norm_num) hBudget'
  have hP₀ : 0 < ((partnerBlock X).card:ℝ) :=
    (div_pos (rpow_pos_of_pos hx₀ (3/4:ℝ)) (by positivity : 0 < 8*L)).trans_le hP
  refine ⟨hP₀,hM,hw₀,hGood.good,?_,?_⟩
  · have hh := hGood.bad
    simp only [log_one,mul_zero,add_zero,one_mul] at hh
    linarith only [hh]
  · intro p hp
    have hh := (abs_le.mp (hGood.hit p hp)).1
    rw [sub_mul,div_mul_eq_mul_div]
    linarith only [hh]

/-- The Appendix B mean-square input gives a distinct positive list
with missed fraction at most `exp (-v)` for every admissible intensity.
The cardinality retains the actual one-draw rate of the chosen modulus. -/
theorem quantitative_budget_of_grid_energy (β a B : ℝ) (hβ : 0 < β) (ha : 0 < a)
    (hB : 0 ≤ B) :
    ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, 1 ≤ v → v ≤ (a/2)*partnerIntensityMax X →
      ∀ w : ℕ, 0 < w → (w:ℝ) ≤ X → (w:ℝ) ≤ exp (log X*(β/2)) →
        partnerTrimmedEnergy X β w ≤ B*((w.totient:ℝ)*X^(3/4:ℝ))*
          exp (-(a*partnerDecayScale X v)) →
        let b := (1-2/log X)*partnerBaseRate (log X) w
        ∃ H : Finset ℤ, AdmissibleShifts (⌊X^β⌋₊:ℝ) H ∧ (∀ j ∈ H, 0 < j) ∧
          H.card ≤ ⌈(v+log 2)/b⌉₊ ∧ inBlockMissFraction X (X^(3/4:ℝ)) H ≤ exp (-v) := by
  filter_upwards [quantitative_grid_good_sources β a B hβ ha hB,
    tendsto_log_atTop.eventually (eventually_gt_atTop (2:ℝ))]
    with X hGood hL v hv hv' w hw₀ hwX hwβ hE
  obtain ⟨hP,hs,_,hG,hbad,hRate⟩ := hGood v hv hv' w hw₀ hwX hwβ hE
  let b := (1-2/log X)*partnerBaseRate (log X) w
  let P := partnerBlock X
  let S := partnerProgressionPool X β w
  let G := partnerAccurate P S (log X) (partnerBaseRate (log X) w)
  have hL₀ : 0 < log X := by linarith
  have hbP : 0 < partnerBaseRate (log X) w := by
    have := Nat.totient_pos.mpr hw₀
    unfold partnerBaseRate
    positivity
  have hb : 0 < b := mul_pos (sub_pos.mpr ((div_lt_one hL₀).mpr hL)) hbP
  have hMax : b ≤ 1 := by
    by_cases hn : G.Nonempty
    · obtain ⟨p,hp⟩ := hn
      refine (hRate p hp).trans ?_
      have hc : (partnerHits P S p).card ≤ S.card := by
        simpa using card_le_card (subset_univ (partnerHits P S p))
      exact (div_le_one (Nat.cast_pos.mpr hs)).mpr (Nat.cast_le.mpr hc)
    · have hG₀ : G = ∅ := not_nonempty_iff_eq_empty.mp hn
      change ((P \ G).card:ℝ) ≤ (P.card:ℝ)*(exp (-v)/2) at hbad
      rw [hG₀,sdiff_empty] at hbad
      have hp : 0 < (P.card:ℝ) := hP
      have ht := exp_le_one_iff.mpr (by linarith : -v ≤ 0)
      nlinarith only [hbad,mul_le_mul_of_nonneg_left ht hp.le,hp]
  exact quantitative_inBlock_budget X (X^(3/4:ℝ)) _ b v G S hG hs
    (Nat.cast_pos.mp hP) hb hMax (zero_le_one.trans hv)
    (fun j hj => (quantitative_progression_pool_bounds X β w hw₀ j hj).1)
    (fun j hj => Nat.cast_le.mpr (quantitative_progression_pool_bounds X β w hw₀ j hj).2) hRate hbad

end PrimeShifts
