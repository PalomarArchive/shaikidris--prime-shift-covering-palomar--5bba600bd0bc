module
public import PrimeSeveralPartnersFinite
public import PrimeShifts.AsymptoticInversion
public import ShiftPNT.IEANTN.Mertens

@[expose] public section

/-! # The order lower bound and the small-radius limit in (1.2) -/

namespace PrimeShifts

open Filter Finset Real
open scoped Topology

/-- The ordinary pair sieve bounds ordered hits, with full multiplicity
when several shifts succeed for one source. -/
theorem eventually_severalPartner_hits_le_singular (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ X : ℝ in atTop, ∀ H : Finset ℤ, (∀ h ∈ H, h ≠ 0) →
      (∑ h ∈ H, ((coveredPrimes X (X^θ) {h}).card : ℝ)) ≤
        ((16392 / θ^2) * X^θ / (log X)^2) * ∑ h ∈ H, singularFactor h.natAbs := by
  filter_upwards [real_power_blocks_pair_bound θ hθ] with X hX
  intro H hH
  calc
    _ ≤ ∑ h ∈ H, (16392 / θ^2) * singularFactor h.natAbs * X^θ / (log X)^2 := by
      refine sum_le_sum fun h hh => ?_
      rw [singleton_coverage_eq]
      exact hX h (hH h hh)
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun h hh => ?_
      ring

/-- A fraction receiving `t` external partners forces the corresponding
singular sum at scale `t log X`. -/
theorem severalPartner_coverage_forces_singular_sum
    (θ c : ℝ) (hθ : 0 < θ) (hc : 0 < c) (hP : ShortIntervalPrimeSupply θ) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ X : ℝ in atTop, ∀ (H : Finset ℤ) (t : ℕ),
      (∀ h ∈ H, h ≠ 0) →
      c * ((primesInBlock X (X^θ)).card : ℝ) ≤ (externalSeveralPartnerSources X (X^θ) H t).card →
      c * lam * ((t : ℝ) * log X) ≤ (16392 / θ^2) * ∑ h ∈ H, singularFactor h.natAbs := by
  obtain ⟨lam, hlam, hsupply⟩ := hP
  refine ⟨lam, hlam, ?_⟩
  filter_upwards [hsupply, eventually_severalPartner_hits_le_singular θ hθ,
    eventually_gt_atTop (1 : ℝ)] with X hPX hhit hX H t hH hcover
  have hL : 0 < log X := log_pos hX
  have hY : 0 < X^θ := rpow_pos_of_pos (by linarith) _
  have hordered : (externalSeveralPartnerSources X (X^θ) H t).card * (t : ℝ) ≤
      ∑ h ∈ H, ((coveredPrimes X (X^θ) {h}).card : ℝ) := by
    exact_mod_cast severalPartnerSources_mul_le_hits X (X^θ) H t
  have hcount := ((mul_le_mul_of_nonneg_left hPX hc.le).trans hcover)
  have ht := (mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg t)).trans hordered
  have hval := mul_le_mul_of_nonneg_right (ht.trans (hhit H hH))
    (show 0 ≤ (log X)^2 / X^θ by positivity)
  have hlo : c * (lam * (X^θ / log X)) * (t : ℝ) * ((log X)^2 / X^θ) =
      c * lam * ((t : ℝ) * log X) := by field_simp
  have hhi : ((16392 / θ^2) * X^θ / (log X)^2 * ∑ h ∈ H, singularFactor h.natAbs) *
      ((log X)^2 / X^θ) = (16392 / θ^2) * ∑ h ∈ H, singularFactor h.natAbs := by field_simp
  rwa [hlo, hhi] at hval

/-- The lower order in (1.2) holds for arbitrary positive integer rank
functions, real radii and admissible lists with external targets. -/
theorem severalPartner_order_lower (θ c : ℝ) (hθ : 0 < θ) (hc : 0 < c)
    (hP : ShortIntervalPrimeSupply θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℝ → ℝ) (t : ℝ → ℕ),
      (∀ᶠ X : ℝ in atTop, 1 ≤ t X) →
      Tendsto (fun X : ℝ => D X / ((t X : ℝ) * log X)) atTop atTop →
      ∀ᶠ X : ℝ in atTop, ∀ H : Finset ℤ, AdmissibleShifts (D X) H →
        c * ((primesInBlock X (X^θ)).card : ℝ) ≤
          (externalSeveralPartnerSources X (X^θ) H (t X)).card →
        C * (((t X : ℝ) * log X) / log (log (D X / ((t X : ℝ) * log X)))) ≤ (H.card : ℝ) := by
  obtain ⟨lam, hlam, hforce⟩ := severalPartner_coverage_forces_singular_sum θ c hθ hc hP
  obtain ⟨J, hJ⟩ := prime_reciprocal_input_of_mertens_bound Mertens.sum_prime_div_eq_log_log
  let a : ℝ := c * lam
  let b : ℝ := (16392 / θ^2) * exp 1 * exp (J+14)
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨C, hC, hinv⟩ := invert_cardinality_paper_scale a b (by dsimp [a]; positivity)
    hb
  refine ⟨C, hC, ?_⟩
  intro D t ht hD
  have hlog := tendsto_log_atTop.comp hD
  have hloglog := tendsto_log_atTop.comp hlog
  filter_upwards [hforce, ht, eventually_gt_atTop (1 : ℝ), hD.eventually (eventually_ge_atTop (1 : ℝ)),
    hlog.eventually (eventually_ge_atTop (1 : ℝ)), hloglog.eventually (eventually_ge_atTop (1 : ℝ))]
    with X hforceX htX hX hU hlogU hloglogU H hH hcover
  let N : ℝ := (t X : ℝ) * log X
  have hN : 0 < N := mul_pos (Nat.cast_pos.mpr (by omega)) (log_pos hX)
  have hDN : N ≤ D X := (one_le_div hN).mp hU
  have hD0 : 0 ≤ D X := hN.le.trans hDN
  have hraw := hforceX H (t X) (fun h hh => (hH h hh).1) hcover
  have hne : H.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty, mul_zero] at hraw
    exact (not_le_of_gt (mul_pos (mul_pos hc hlam) hN)) hraw
  have hk : (0 : ℝ) < H.card := Nat.cast_pos.mpr hne.card_pos
  have hright := admissible_holder_optimized J (D X) hD0 hJ H hne hH
  have hsmall : 1 ≤ (2 * (⌊D X⌋₊ : ℝ)) / H.card :=
    signed_ratio_ge_one H ⌊D X⌋₊ hne (admissible_natAbs_bound (D X) hD0 H hH)
  have hbig : (2 * (⌊D X⌋₊ : ℝ)) / H.card ≤ (2 * D X) / H.card := by
    gcongr
    exact Nat.floor_le hD0
  have hlogs : log (log ((2 * (⌊D X⌋₊ : ℝ)) / H.card) + 4) ≤
      log (log ((2 * D X) / H.card) + 4) := by
    have hi := log_le_log (by linarith : 0 < (2 * (⌊D X⌋₊ : ℝ)) / H.card) hbig
    have hl := log_nonneg hsmall
    exact log_le_log (by linarith) (by linarith)
  have hstrength : a * N ≤ b * ((H.card : ℝ) * log (log ((2 * D X) / H.card) + 4)) := by
    have hs := hraw.trans (mul_le_mul_of_nonneg_left hright (by positivity : 0 ≤ 16392 / θ^2))
    have hl := mul_le_mul_of_nonneg_left hlogs (show 0 ≤ b * (H.card : ℝ) by positivity)
    dsimp [a, b] at *
    nlinarith
  exact hinv (D X) N H.card hN hDN hk hlogU hloglogU hstrength

/-- The singular sum over any signed radius has a linear upper bound. -/
theorem severalPartner_singular_sum_le_radius :
    ∃ B : ℝ, 0 < B ∧ ∀ (D : ℝ) (H : Finset ℤ), 0 ≤ D → AdmissibleShifts D H →
      ∑ h ∈ H, singularFactor h.natAbs ≤ B * D := by
  let B := 2 * (singularFactor (primorial 3))^2 * exp 8
  have hB : 0 < B := by
    have := singularFactor_pos (primorial 3)
    dsimp [B]
    positivity
  refine ⟨B, hB, ?_⟩
  intro D H hD hH
  let R := ⌊D⌋₊
  have hH₂ : ∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ R := admissible_natAbs_bound D hD H hH
  have hfinite := signed_moment_bound H R 2 hH₂
  have hmoment := singular_moment_bounded_by_small_primes R 2 (by norm_num)
  calc
    _ ≤ ∑ h ∈ H, singularFactor h.natAbs ^ 2 := sum_le_sum fun h _ =>
      le_self_pow₀ (one_le_singularFactor _) (by norm_num)
    _ ≤ 2 * ∑ n ∈ Icc 1 R, singularFactor n ^ 2 := hfinite
    _ ≤ 2 * ((R : ℝ) * ((singularFactor (primorial 3))^2 * exp 8)) := by gcongr
    _ ≤ B * D := by
      have hR : (R : ℝ) ≤ D := Nat.floor_le hD
      rw [show 2*((R : ℝ)*((singularFactor (primorial 3))^2*exp 8)) = B*(R : ℝ) by
        dsimp [B]
        ring]
      exact mul_le_mul_of_nonneg_left hR hB.le

/-- A uniform quantitative bound on the fraction with at least `t`
external partners, for all lists in a real radius. -/
theorem severalPartner_fraction_le_radius (θ : ℝ) (hθ : 0 < θ) (hP : ShortIntervalPrimeSupply θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ (D : ℝ) (H : Finset ℤ) (t : ℕ),
      0 ≤ D → AdmissibleShifts D H → 1 ≤ t →
      ((externalSeveralPartnerSources X (X^θ) H t).card : ℝ) / (primesInBlock X (X^θ)).card ≤
        K * (D / ((t : ℝ) * log X)) := by
  obtain ⟨lam, hlam, hsupply⟩ := hP
  obtain ⟨B, hB, hsing⟩ := severalPartner_singular_sum_le_radius
  let C : ℝ := 16392 / θ^2
  let K : ℝ := C * B / lam
  refine ⟨K, by dsimp [K,C]; positivity, ?_⟩
  filter_upwards [hsupply, eventually_severalPartner_hits_le_singular θ hθ,
    eventually_gt_atTop (1 : ℝ)] with X hPX hhit hX D H t hD hH ht
  let L := log X
  let Y := X^θ
  let P : ℝ := (primesInBlock X Y).card
  let Q : ℝ := (externalSeveralPartnerSources X Y H t).card
  have hL : 0 < L := log_pos hX
  have hY : 0 < Y := rpow_pos_of_pos (by linarith) _
  have htR : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPpos : 0 < P := lt_of_lt_of_le (by positivity : 0 < lam * (Y/L)) hPX
  have hs : lam * Y ≤ P * L := (div_le_iff₀ hL).mp (by simpa only [mul_div_assoc] using hPX)
  have hpair : Q * t ≤ ∑ h ∈ H, ((coveredPrimes X Y {h}).card : ℝ) := by
    dsimp [Q]
    exact_mod_cast severalPartnerSources_mul_le_hits X Y H t
  have hbound : Q * t ≤ (C * Y / L^2) * (B * D) :=
    (hpair.trans (hhit H (fun h hh => (hH h hh).1))).trans
      (mul_le_mul_of_nonneg_left (hsing D H hD hH) (by positivity))
  change Q / P ≤ K * (D / ((t : ℝ) * L))
  calc
    _ = Q * L / (P * L) := by field_simp
    _ ≤ Q * L / (lam * Y) := div_le_div_of_nonneg_left (by positivity) (by positivity) hs
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (mul_pos hlam hY) (mul_pos htR hL)).mpr
      have hscaled := mul_le_mul_of_nonneg_right hbound (show 0 ≤ L^2 by positivity)
      rw [show C * Y / L^2 * (B * D) * L^2 = C*B*D*Y by field_simp] at hscaled
      rw [show K * D * (lam * Y) = C*B*D*Y by dsimp [K]; field_simp]
      convert hscaled using 1
      ring

/-- The full list of signed integer shifts within a real radius. -/
noncomputable def fullSeveralPartnerShiftList (D : ℝ) : Finset ℤ :=
  (Icc (-((⌊D⌋₊:ℕ):ℤ)) (⌊D⌋₊:ℕ)).erase 0

theorem mem_fullSeveralPartnerShiftList {D : ℝ} (hD : 0 ≤ D) (h : ℤ) :
    h ∈ fullSeveralPartnerShiftList D ↔ h ≠ 0 ∧ |(h : ℝ)| ≤ D := by
  simp only [fullSeveralPartnerShiftList, mem_erase, mem_Icc, ← abs_le]
  rw [← Int.natCast_natAbs, Nat.cast_le, Nat.le_floor_iff hD,
    ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

/-- If `D = o(t log X)`, even the full radius gives `t` partners to a
vanishing fraction. The conclusion allows external targets. -/
theorem severalPartner_full_radius_fraction_tendsto (θ : ℝ) (hθ : 0 < θ)
    (hP : ShortIntervalPrimeSupply θ) (D : ℝ → ℝ) (t : ℝ → ℕ)
    (hD : ∀ᶠ X : ℝ in atTop, 0 ≤ D X) (ht : ∀ᶠ X : ℝ in atTop, 1 ≤ t X)
    (hsmall : Tendsto (fun X : ℝ => D X / ((t X : ℝ) * log X)) atTop (𝓝 0)) :
    Tendsto (fun X : ℝ =>
      ((externalSeveralPartnerSources X (X^θ) (fullSeveralPartnerShiftList (D X)) (t X)).card : ℝ) /
        (primesInBlock X (X^θ)).card) atTop (𝓝 0) := by
  obtain ⟨K, hK, hbound⟩ := severalPartner_fraction_le_radius θ hθ hP
  have hlim := hsmall.const_mul K
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall (fun _ => by positivity)
  · filter_upwards [hbound, hD, ht] with X hb hDX htX
    exact hb (D X) (fullSeveralPartnerShiftList (D X)) (t X) hDX
      (fun h hh => (mem_fullSeveralPartnerShiftList hDX h).mp hh) htX

end PrimeShifts
