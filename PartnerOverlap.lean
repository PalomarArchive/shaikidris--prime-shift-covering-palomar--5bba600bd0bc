module
public import PartnerPoolSize
public import PartnerSingularMaximum
public import PartnerSieveHits
@[expose] public section

/-!
# Uniform two-point upper bound on the prescribed block

The estimate is linear in w/φ(w). It applies even if the primorial is
replaced by an arbitrary positive divisor, with no prime-supply hypothesis.
-/

namespace PrimeShifts
open Real Filter Finset

private theorem partner_cost_bound {M d : ℕ} {B L β : ℝ}
    (hB : 0 < B) (hL : 0 < L) (ha : 1 ≤ log L) (hb : 0 < β)
    (hs : singularFactor d ≤ B * log L) (hm : L * (β/2) ≤ log (M:ℝ))
    (he : 18 * (Nat.sqrt M:ℝ) ≤ (M:ℝ) / (log (M:ℝ))^2) :
    partnerSieveCost M d ≤ (2048*B+1)*log L*M / (L*(β/2))^2 := by
  have ha' : 0 < log L := zero_lt_one.trans_le ha
  unfold partnerSieveCost
  refine (add_le_add le_rfl he).trans ?_
  rw [← add_div, ← add_one_mul]
  refine le_trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hm 2))
  exact mul_le_mul_of_nonneg_right (by linarith only [hs,ha]) (by positivity)

private theorem partner_difference_bound {X : ℝ} {p q w : ℕ}
    (hx : 4 ≤ X) (hw : (w:ℝ) ≤ X) (hq : q ∈ partnerBlock X) :
    ((2*w*(q-p):ℕ):ℝ) ≤ exp (3*log X) := by
  have hx0 : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hq₁ := (mem_Ioc.mp (mem_filter.mp hq).1).2
  have hq₂ : (q:ℝ) ≤ X + X^(3/4:ℝ) :=
    (Nat.cast_le.mpr hq₁).trans (Nat.floor_le (by positivity))
  have hq₃ : ((q-p:ℕ):ℝ) ≤ 2*X := by
    refine (Nat.cast_le.mpr (Nat.sub_le q p)).trans ?_
    linarith only [hq₂,rpow_le_self_of_one_le hx1 (by norm_num : (3/4:ℝ) ≤ 1)]
  have he : exp (3*log X) = X^3 := by
    simpa only [Nat.cast_ofNat,exp_log hx0] using exp_nat_mul (log X) 3
  rw [he,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) hq₃
    (by positivity) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg X)]

private theorem partner_drop_totient {H B L β : ℝ} {w M : ℕ}
    (hH : 0 ≤ H) (hw : 0 < w) (hl : 0 < L) (hb : 0 < β)
    (h : H * (2*w).totient ≤ ((2*w:ℕ):ℝ) *
      ((2048*B+1)*log L*M / (L*(β/2))^2)) :
    H ≤ (8*(2048*B+1)/β^2)*partnerBaseRate L w*(log L/L)*M := by
  have ht : 0 < (w.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hw
  have hu : w.totient ≤ (2*w).totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr (by positivity))
      (Nat.totient_dvd_of_dvd (dvd_mul_left w 2))
  apply le_of_mul_le_mul_right _ ht
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) hH).trans (h.trans ?_)
  rw [partnerBaseRate,Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by field_simp; ring)

theorem partner_overlap_mixed (β : ℝ) (hb : 0 < β) (hb' : β ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ v : ℝ, 1 ≤ v → ∀ w, PartnerModulus X v w →
      let s := partnerProgressionPool X β w
      let P := partnerBlock X
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
        ((partnerHits P s p ∩ partnerHits P s q).card:ℝ) ≤
          K * partnerBaseRate (log X) w * (log (log X)/log X) * s.card := by
  obtain ⟨B,hB,hS⟩ := partner_singular_maximum
  refine ⟨8*(2048*B+1)/β^2,by positivity,?_⟩
  filter_upwards [partner_length_bounds β hb, partner_modulus_small 1 (by norm_num),
    eventually_ge_atTop 4,tendsto_log_atTop.eventually (eventually_ge_atTop 10),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 1)]
    with X hM hw' hx hl ha v hv w hw
  have hw₀ := hw.1
  have hx₀ : 0 < X := by linarith
  have hX : 1 ≤ X := by linarith
  have hwX : (w:ℝ) ≤ X := by simpa only [mul_one,exp_log hx₀] using hw' v hv w hw
  have hl₀ : 0 < log X := by linarith
  obtain ⟨hM₁,hM₂,hM₃⟩ := hM v hv w hw
  let s := partnerProgressionPool X β w
  let P := partnerBlock X
  have hpair (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P) (hpq : p < q) :
      ((partnerHits P s p ∩ partnerHits P s q).card:ℝ) ≤
        (8*(2048*B+1)/β^2)*partnerBaseRate (log X) w*(log (log X)/log X)*s.card := by
    have hS' := hS (log X) hl (2*w*(q-p)) (by have := Nat.sub_pos_of_lt hpq; positivity)
      (partner_difference_bound hx hwX hq)
    have hC := partner_cost_bound hB hl₀ ha hb hS' hM₂ hM₃
    have h := partner_actual_affine_sieve X β w p q hX hb' hw₀ hp hpq hM₁
    rw [show s.card = _ from partnerProgressionPool_card X β w hw₀]
    exact partner_drop_totient (by positivity) hw₀ hl₀ hb
      (h.trans (mul_le_mul_of_nonneg_left hC (by positivity)))
  dsimp only
  intro p hp q hq hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hpair p q hp hq h
  rw [inter_comm]
  exact hpair q p hq hp h

end PrimeShifts
