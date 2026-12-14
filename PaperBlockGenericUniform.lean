module
public import PaperBlockRealRadiusSource
public import PaperBlockGenericGapObstruction
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Uniform real-block obstruction across every admissible weighted shift set,
conditional on the common source-window estimate and displayed witnesses. -/
theorem paper_block_uniform_missed_fraction_of_integer_source_level
    (θ level : ℝ) (hlevelpos : 0 < level) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ G : ℝ → ℝ) (half : Bool)
    (η r : ℝ) (hη : 0 < η) (hr : 0 < r)
    (hlevel : (η+η)+(η+η) < level)
    (hwindow : (η+η)+(η+η)+1/2 < θ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, η ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (g : ℝ → ℝ) (β Λ : ℝ) (hM : 0 < M) (hβ : 0 < β) (hΛ : 0 < Λ)
    (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgv : ∃ s : ℝ, 0 < s ∧ ∀ u, u < s → g u = 0)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hgmoment : (∫ u, u*(g u)^2) < β/2)
    (hχbound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hone : ∀ x, |x| ≤ β → χ x = 1)
    (hwformula : w = fun u => (M:ℝ)/Real.sqrt Λ*g ((M:ℝ)*u))
    (C0 B : ℝ) (hB : 0 ≤ B) (hbudget : 4*C0 ≤ Λ)
    (hg : ∀ u, 0 ≤ g u) (hgzero : ∀ u, u < 0 → g u = 0)
    (hlip : ∀ s t, |χ s - χ t| ≤ B*|s-t|) (hG0 : G 0 = 1)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (hGs : ∀ x, η ≤ x → G x = 0)
    (hcoefficient : (∫ x : ℝ in Ioi 0, (deriv G x)^2) *
      (C0 * (((B / ((M:ℝ)*Real.sqrt Λ)) * ∫ u, |u| * g u)^2 + (1/2:ℝ)^(M/2))) ≤ 1/4)
    (D : ℝ → ℤ) (C0pos : 0 < C0)
    (hD : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < level →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k))
 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      (∀ a ∈ H, a ≠ 0 ∧ |a| ≤ D L) →
      (∑ h ∈ H, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C0*L/4 →
      let X := paperBlockStart half θ L
      let Y := paperBlockLength half θ L
      let P := primesInBlock X Y
      δ ≤ ((P \ coveredPrimes X Y H).card:ℝ)/P.card := by
  classical
  let S : ℝ → Finset (Finset ℤ) := fun L =>
    (((Finset.Icc (-(D L)) (D L)).erase 0).powerset).filter
      (fun H => (∑ h ∈ H, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C0*L/4)
  let score : ℝ → Finset ℤ → ℝ := fun L H =>
    let X := paperBlockStart half θ L
    let Y := paperBlockLength half θ L
    let P := primesInBlock X Y
    ((P \ coveredPrimes X Y H).card:ℝ)/P.card
  have hne : ∀ᶠ L : ℝ in atTop, (S L).Nonempty := by
    filter_upwards [hD] with L hL
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    simp only [Finset.sum_empty]
    exact div_nonneg (mul_nonneg C0pos.le hL.1.le) (by norm_num)
  let pick : ℝ → Finset ℤ := fun L =>
    if h : (S L).Nonempty then Classical.choose (Finset.exists_min_image (S L) (score L) h) else ∅
  have hpick : ∀ᶠ L : ℝ in atTop, pick L ∈ S L ∧ ∀ H ∈ S L, score L (pick L) ≤ score L H := by
    filter_upwards [hne] with L hL
    dsimp [pick]
    rw [dif_pos hL]
    exact Classical.choose_spec (Finset.exists_min_image (S L) (score L) hL)
  have hs : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ pick L, a ≠ 0 ∧ |a| ≤ D L := by
    filter_upwards [hD,hpick] with L hd hp
    refine ⟨hd.1, hd.2.1, hd.2.2, ?_⟩
    intro a ha
    have h := Finset.mem_powerset.mp (Finset.mem_filter.mp hp.1).1 ha
    have ⟨ha0,haI⟩ := Finset.mem_erase.mp h
    exact ⟨ha0,abs_le.mpr (Finset.mem_Icc.mp haI)⟩
  have hwts : ∀ᶠ L : ℝ in atTop,
      (∑ h ∈ pick L, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C0*L/4 :=
    hpick.mono (fun L h => (Finset.mem_filter.mp h.1).2)
  obtain ⟨δ,hδ,hbound⟩ := paper_block_missed_fraction_of_integer_source_level θ level hθlow hθ M w χ G half η r hη hr hlevel hwindow
    hw hwcompact hχ hcut hvanish g β Λ hM hβ hΛ hgs hgc hgv hmass hsquare hgmoment hχbound hone hwformula
    C0 B hB hbudget hg hgzero hlip hG0 hG hGc hGs hcoefficient pick D C0pos hs hwts hsource
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hpick,hbound] with L hp hb H hH hweight
  have hmem : H ∈ S L := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, hweight⟩
    intro a ha
    exact Finset.mem_erase.mpr ⟨(hH a ha).1, Finset.mem_Icc.mpr (abs_le.mp (hH a ha).2)⟩
  exact hb.trans (hp.2 H hmem)


/-- Uniform paper-block obstruction with the test functions constructed,
conditional only on the source-window estimate and explicit shift budgets. -/
theorem paper_block_uniform_obstruction_prepared_of_integer_source_level
    (θ level : ℝ) (hlevelpos : 0 < level) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1) (half : Bool)
    (C0 : ℝ) (hC0 : 0 < C0) (D : ℝ → ℤ)
    (hD : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < level →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k))
 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      (∀ a ∈ H, a ≠ 0 ∧ |a| ≤ D L) →
      (∑ h ∈ H, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C0*L/4 →
      let X := paperBlockStart half θ L
      let Y := paperBlockLength half θ L
      let P := primesInBlock X Y
      δ ≤ ((P \ coveredPrimes X Y H).card:ℝ)/P.card := by
  let d : ℝ := min level (θ-1/2)
  have hd : 0 < d := by dsimp [d]; apply lt_min <;> linarith
  have hd1 : d ≤ level := min_le_left _ _
  have hd2 : d ≤ θ-1/2 := min_le_right _ _
  let η : ℝ := d/8
  have hη : 0 < η := by dsimp [η]; linarith
  have hlevel : (η+η)+(η+η) < level := by dsimp [η]; linarith
  have hwindow : (η+η)+(η+η)+1/2 < θ := by dsimp [η]; linarith
  let Λ : ℝ := 4*C0+1
  let β : ℝ := η/2
  have hΛ : 0 < Λ := by dsimp [Λ]; linarith
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβη : β < η := by dsimp [β]; linarith
  have hbudget : 4*C0 ≤ Λ := by dsimp [Λ]; linarith
  obtain ⟨G,hG,hGc,hG0,hGs,_,_⟩ := exists_smooth_prime_marker η hη
  obtain ⟨g,χ,B,M,hgs,hgc,hg,hgv,hmass,hsquare,hgmoment,hχ,hχc,hχbound,hone,hcut,hB,hlip,hM,hcoeff⟩ :=
    exists_prepared_cancellation_data Λ β η C0 G hΛ hβ hβη
  let w : ℝ → ℝ := fun u => (M:ℝ)/Real.sqrt Λ*g ((M:ℝ)*u)
  have hMpos : (0:ℝ) < M := by exact_mod_cast hM
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul (hgs.comp (contDiff_const.mul contDiff_id))
  have hwc : HasCompactSupport w := by
    have hsc : HasCompactSupport (fun u : ℝ => g ((M:ℝ)*u)) := by
      simpa only [smul_eq_mul] using hgc.comp_smul (ne_of_gt hMpos)
    exact hsc.mul_left
  obtain ⟨r,hr,hzero⟩ := hgv
  have hr' : 0 < r/(M:ℝ) := div_pos hr hMpos
  have hvanish : ∀ x, x < r/(M:ℝ) → w x = 0 := by
    intro x hx
    have hx' : (M:ℝ)*x < r := by
      have hh := (lt_div_iff₀ hMpos).mp hx
      nlinarith
    simp [w,hzero _ hx']
  exact paper_block_uniform_missed_fraction_of_integer_source_level θ level hlevelpos hθlow hθ M w χ G half η (r/(M:ℝ))
    hη hr' hlevel hwindow hw hwc hχ hcut hvanish g β Λ hM hβ hΛ hgs hgc ⟨r,hr,hzero⟩
    hmass hsquare hgmoment hχbound hone rfl C0 B hB hbudget hg (fun u hu => hzero u (by linarith))
    hlip hG0 hG hGc hGs hcoeff.le D hC0 hD hsource


/-- Uniform obstruction for all sets inside a linear radius. -/
theorem paper_block_uniform_bounded_radius_of_integer_source_level
    (θ level : ℝ) (hlevelpos : 0 < level) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1) (half : Bool)
    (B : ℝ) (hB : 0 ≤ B) (D : ℝ → ℤ)
    (hD : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ (D L:ℝ) ≤ B*L)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < level →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k))
 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      (∀ a ∈ H, a ≠ 0 ∧ |a| ≤ D L) →
      let X := paperBlockStart half θ L
      let Y := paperBlockLength half θ L
      let P := primesInBlock X Y
      δ ≤ ((P \ coveredPrimes X Y H).card:ℝ)/P.card := by
  obtain ⟨A,hA,hweight⟩ := truncated_shift_weight_sum_linear_radius
  let C0 : ℝ := 4*A*B+1
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  have hd : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 :=
    hD.mono (fun L h => ⟨h.1,h.2.1,h.2.2.1⟩)
  obtain ⟨δ,hδ,hout⟩ := paper_block_uniform_obstruction_prepared_of_integer_source_level θ level hlevelpos hθlow hθ half C0 hC0 D hd hsource
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hD,hout,eventually_ge_atTop (1:ℝ)] with L hd ho hL H hH
  apply ho H hH
  let R : ℕ := (D L).toNat
  have hD0 : 0 ≤ D L := by omega
  have hR : (R:ℝ) = (D L:ℝ) := by
    dsimp [R]
    exact_mod_cast Int.toNat_of_nonneg hD0
  have hH' : ∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ R := by
    intro h hh
    refine ⟨(hH h hh).1,?_⟩
    have hh' := (hH h hh).2
    have hcast : (R:ℤ) = D L := Int.toNat_of_nonneg hD0
    rw [← hcast, ← Int.natCast_natAbs] at hh'
    exact_mod_cast hh'
  have hh := hweight (smallRadiusCutoff L) R H hH'
  have hscale := mul_le_mul_of_nonneg_left (show (R:ℝ) ≤ B*L by rw [hR]; exact hd.2.2.2) hA.le
  have hcompare : A*(R:ℝ) ≤ C0*L/4 := by dsimp [C0]; nlinarith
  exact hh.trans hcompare

/-- Uniform obstruction for the manuscript's divergent-radius list budget. -/
theorem paper_block_uniform_divergent_radius_of_integer_source_level
    (θ level : ℝ) (hlevelpos : 0 < level) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1) (half : Bool)
    (C : ℝ) (hC : 0 ≤ C) (R : ℝ → ℕ)
    (hR : Tendsto (fun L : ℝ => (R L:ℝ)/L) atTop atTop)
    (hcap : ∀ᶠ L : ℝ in atTop, (R L:ℝ) ≤ L^2)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < level →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k))
 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      (∀ a ∈ H, a ≠ 0 ∧ a.natAbs ≤ R L) →
      ((H.card:ℝ) ≤ C*L / Real.log (Real.log ((R L:ℝ)/L))) →
      let X := paperBlockStart half θ L
      let Y := paperBlockLength half θ L
      let P := primesInBlock X Y
      δ ≤ ((P \ coveredPrimes X Y H).card:ℝ)/P.card := by
  obtain ⟨A,hA,hweight⟩ := radius_dependent_weight_budget_eventually C hC R hR
  let C0 : ℝ := 4*A*(6*C+2)+1
  let D : ℝ → ℤ := fun L => (R L:ℤ)
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  have hD : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 := by
    filter_upwards [hcap,hR.eventually_ge_atTop 1,eventually_ge_atTop (1:ℝ)] with L hc hr hL
    have hr' : L ≤ (R L:ℝ) := (one_le_div (by linarith)).mp hr
    have hrpos : 1 ≤ R L := by
      have hh : (1:ℝ) ≤ R L := by linarith
      exact_mod_cast hh
    refine ⟨by linarith,?_,hc⟩
    change (1:ℤ) ≤ (R L:ℤ)
    exact_mod_cast hrpos
  obtain ⟨δ,hδ,hout⟩ := paper_block_uniform_obstruction_prepared_of_integer_source_level θ level hlevelpos hθlow hθ half C0 hC0 D hD hsource
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hweight,hout,eventually_ge_atTop (1:ℝ)] with L hw ho hL H hH hb
  apply ho H
  · intro a ha
    refine ⟨(hH a ha).1,?_⟩
    change |a| ≤ (R L:ℤ)
    rw [← Int.natCast_natAbs]
    exact_mod_cast (hH a ha).2
  · have hh := hw (smallRadiusCutoff L) H hH hb
    have hc : A*(6*C+2)*L ≤ C0*L/4 := by dsimp [C0]; nlinarith
    exact hh.trans hc


/-- Bounded real radii inherit the uniform missed-prime obstruction. -/
theorem paper_block_bounded_real_radius_uniform_of_integer_source_level
    (θ level : ℝ) (hlevelpos : 0 < level) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1) (half : Bool) (B : ℝ)
    (hB : 0 ≤ B) (d : ℝ → ℝ)
    (hd : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ d L ∧ d L ≤ L^2 ∧ d L ≤ B*L)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < level →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k))
 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      AdmissibleShifts (d L) H →
      δ ≤ ((primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L) \ coveredPrimes (paperBlockStart half θ L) (paperBlockLength half θ L) H).card:ℝ) /
        (primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L)).card := by
  let D : ℝ → ℤ := fun L => (⌊d L⌋₊:ℤ)
  have hD : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ (D L:ℝ) ≤ B*L := by
    filter_upwards [hd] with L h
    have hd0 : 0 ≤ d L := by linarith [h.2.1]
    have hfloor : 1 ≤ ⌊d L⌋₊ := (Nat.le_floor_iff hd0).2 (by simpa using h.2.1)
    have hle : (D L:ℝ) ≤ d L := Nat.floor_le hd0
    refine ⟨h.1,?_,hle.trans h.2.2.1,hle.trans h.2.2.2⟩
    change (1:ℤ) ≤ (⌊d L⌋₊:ℤ)
    exact_mod_cast hfloor
  obtain ⟨δ,hδ,hbound⟩ := paper_block_uniform_bounded_radius_of_integer_source_level θ level hlevelpos hθlow hθ half B hB D hD hsource
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hbound,hd] with L hL hdL H hH
  apply hL H
  intro a ha
  have hh := admissible_natAbs_bound (d L) (by linarith [hdL.2.1]) H hH a ha
  refine ⟨hh.1,?_⟩
  change |a| ≤ (⌊d L⌋₊:ℤ)
  rw [← Int.natCast_natAbs]
  exact_mod_cast hh.2

/-- Divergent real radii inherit the uniform missed-prime obstruction at
the manuscript's dimensionless cardinality budget. -/
theorem paper_block_divergent_real_radius_uniform_of_integer_source_level
    (θ level : ℝ) (hlevelpos : 0 < level) (hθlow : (4:ℝ)/7 < θ) (hθ : θ ≤ 1) (half : Bool) (C : ℝ)
    (hC : 0 ≤ C) (d : ℝ → ℝ)
    (hd : Tendsto (fun L : ℝ => d L/L) atTop atTop)
    (hupper : ∀ᶠ L : ℝ in atTop, d L ≤ L^2)
    (hsource : ∀ ψ : ℝ, 0 < ψ → ψ < level →
      ∀ k : ℕ, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
        ∀ᶠ L : ℝ in atTop,
          let T : ℝ := ⌊2*Real.exp L⌋₊
          (∑ q ∈ Finset.Icc 1 ⌊T^ψ/(Real.log T)^C⌋₊,
            sourceWindowMaximum sourceMangoldtKernel T (T^θ) q) ≤
            K*(T^θ/(Real.log T)^k))
 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      AdmissibleShifts (d L) H →
      (H.card:ℝ) * Real.log (Real.log (d L/L)) / L ≤ C →
      δ ≤ ((primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L) \ coveredPrimes (paperBlockStart half θ L) (paperBlockLength half θ L) H).card:ℝ) /
        (primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L)).card := by
  let R : ℝ → ℕ := fun L => ⌊d L⌋₊
  have hR := direct_floor_ratio_tendsto d hd
  have hRupper : ∀ᶠ L : ℝ in atTop, (R L:ℝ) ≤ L^2 := by
    filter_upwards [hupper,eventually_ge_atTop (0:ℝ)] with L hu hL
    by_cases h : 0 ≤ d L
    · exact (Nat.floor_le h).trans hu
    · simp only [R,Nat.floor_eq_zero.mpr (by linarith : d L < 1),Nat.cast_zero]
      positivity
  obtain ⟨δ,hδ,hbound⟩ := paper_block_uniform_divergent_radius_of_integer_source_level θ level hlevelpos hθlow hθ half C hC R hR hRupper hsource
  have hlog := Real.tendsto_log_atTop.comp hR
  have hdouble := Real.tendsto_log_atTop.comp hlog
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hbound,hR.eventually_ge_atTop 2,hlog.eventually_ge_atTop 1,
    hdouble.eventually_ge_atTop 1,hd.eventually_ge_atTop 2,eventually_ge_atTop (1:ℝ)]
    with L hboundL hfloor hlogL hdoubleL hdL hL H hH hbudget
  simp only [Function.comp_apply] at hlogL hdoubleL
  have hLpos : 0 < L := by linarith
  have hd0 : 0 ≤ d L := by
    have hh := (le_div_iff₀ hLpos).mp hdL
    nlinarith
  have hH' := admissible_natAbs_bound (d L) hd0 H hH
  apply hboundL H hH'
  have hfloorle : (R L:ℝ)/L ≤ d L/L := div_le_div_of_nonneg_right (Nat.floor_le hd0) hLpos.le
  have hinner := Real.log_le_log (show 0 < (R L:ℝ)/L by linarith) hfloorle
  have houter := Real.log_le_log (show 0 < Real.log ((R L:ℝ)/L) by linarith) hinner
  have hdoublepos : 0 < Real.log (Real.log (d L/L)) := by linarith
  have hcard : (H.card:ℝ) ≤ C*L / Real.log (Real.log (d L/L)) := by
    apply (le_div_iff₀ hdoublepos).2
    have hh := (div_le_iff₀ hLpos).mp hbudget
    nlinarith
  have hcomp := div_le_div_of_nonneg_left (show 0 ≤ C*L by positivity)
    (show 0 < Real.log (Real.log ((R L:ℝ)/L)) by linarith) houter
  exact hcard.trans hcomp


#print axioms paper_block_uniform_missed_fraction_of_integer_source_level
#print axioms paper_block_uniform_obstruction_prepared_of_integer_source_level
#print axioms paper_block_uniform_bounded_radius_of_integer_source_level
#print axioms paper_block_uniform_divergent_radius_of_integer_source_level
#print axioms paper_block_bounded_real_radius_uniform_of_integer_source_level
#print axioms paper_block_divergent_real_radius_uniform_of_integer_source_level
end PrimeShifts
