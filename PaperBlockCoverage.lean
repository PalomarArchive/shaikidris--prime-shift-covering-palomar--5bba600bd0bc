module
public import PaperBlockFourthSource
public import SmallRadiusSelectedObstruction
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped Topology

/-- On either real paper block, class filtering preserves coverage for
quadratically bounded shifts. -/
theorem paper_block_coverage_filter_good (θ : ℝ) (half : Bool) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : Finset ℤ) (D : ℤ),
      (D:ℝ) ≤ L^2 → (∀ a ∈ H, |a| ≤ D) →
      ∀ n ∈ primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L),
        n ∈ coveredPrimes (paperBlockStart half θ L) (paperBlockLength half θ L) H ↔
        n ∈ coveredPrimes (paperBlockStart half θ L) (paperBlockLength half θ L)
          (H.filter (shiftGoodInClass (primorial (smallRadiusCutoff L))
            (n % primorial (smallRadiusCutoff L)))) := by
  filter_upwards [(Real.tendsto_exp_div_pow_atTop 3).eventually_ge_atTop 2,
    eventually_ge_atTop (2:ℝ)] with L hexp hL H D hD hshift n hn
  have hLpos : 0 < L := by linarith
  have h2pow : 2*L^3 ≤ Real.exp L := (le_div_iff₀ (pow_pos hLpos 3)).mp hexp
  have hW := small_radius_primorial_le_cube L (by linarith)
  have hL2 : L^2 < L^3 := by nlinarith [sq_nonneg (L-1)]
  have hsum : ((primorial (smallRadiusCutoff L):ℝ) + (D:ℝ)) < Real.exp L := by linarith
  have hX : 0 ≤ paperBlockStart half θ L := by cases half <;> simp [paperBlockStart] <;> positivity
  have hY : 0 ≤ paperBlockLength half θ L := by cases half <;> simp [paperBlockLength] <;> positivity
  have hnlo := (prime_in_real_block_bounds _ _ hX hY n hn).2.1
  have hreal : Real.exp L ≤ (n:ℝ) := by
    cases half <;> simp only [paperBlockStart,Bool.false_eq_true,ite_false,ite_true] at hnlo
    · exact hnlo
    · have := Real.exp_pos (θ*L); linarith
  have hsumint : ((primorial (smallRadiusCutoff L):ℤ) + D) < (n:ℤ) := by exact_mod_cast hsum.trans_le hreal
  exact coverage_filter_good_of_source_gap _ _ H _ _ n D (primorial_pos _) rfl hsumint hshift

/-- Zero class-filtered hits are exactly the missed source primes. -/
theorem paper_block_class_hits_match_missed (θ : ℝ) (half : Bool) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : Finset ℤ) (D : ℤ),
      (D:ℝ) ≤ L^2 → (∀ a ∈ H, |a| ≤ D) → ∀ (c n : ℕ),
      n ∈ primesInBlock (paperBlockStart half θ L) (paperBlockLength half θ L) →
      n % primorial (smallRadiusCutoff L) = c →
      (((H.filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) c)).filter
        (fun a => ((n:ℤ)+a).toNat.Prime)).card = 0 ↔
        n ∉ coveredPrimes (paperBlockStart half θ L) (paperBlockLength half θ L) H) := by
  filter_upwards [paper_block_coverage_filter_good θ half] with L hgeom H D hD hshift c n hn hc
  have he := signed_prime_hit_zero_iff_missed _ _
    (H.filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) c)) n hn
  have hcov := hgeom H D hD hshift n hn
  rw [hc] at hcov
  exact he.trans (not_congr hcov.symm)

/-- The class moment inequalities imply missed mass on either real block;
prime-atom control remains an explicit finite hypothesis. -/
theorem paper_block_actual_moment_obstruction (θ : ℝ) (half : Bool) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : Finset ℤ) (D : ℤ) (C : Finset ℕ)
      (M : ℕ) (w χ : ℝ → ℝ) (a b A : ℝ),
      let X := paperBlockStart half θ L
      let Y := paperBlockLength half θ L
      let P := primesInBlock X Y
      let W := primorial (smallRadiusCutoff L)
      let J := fun c => H.filter (shiftGoodInClass W c)
      let z := fun c n => fullSimplexDivisorWeight n M w χ L (J c)
      let hits := fun c n => ((J c).filter (fun h => ((n:ℤ)+h).toNat.Prime)).card
      (D:ℝ) ≤ L^2 → (∀ h ∈ H, |h| ≤ D) → 0 < Y →
      0 ≤ a → 0 < b → 0 < A →
      (Nat.totient W:ℝ) ≤ 2*(C.card:ℝ) →
      (∀ n ∈ P, Real.log n / Y ≤ A / P.card) →
      (∀ c ∈ C, a/(Nat.totient W:ℝ) ≤
        (∑ n ∈ P.filter (fun n => n%W=c), (Real.log n/Y)*(z c n)^2) -
        (∑ n ∈ P.filter (fun n => n%W=c), (Real.log n/Y)*(hits c n:ℝ)*(z c n)^2)) →
      (∀ c ∈ C, (∑ n ∈ P.filter (fun n => n%W=c), (Real.log n/Y)*(z c n)^4) ≤
        b/(Nat.totient W:ℝ)) →
      a^2/b/(2*A) ≤ ((P \ coveredPrimes X Y H).card:ℝ)/P.card := by
  filter_upwards [paper_block_class_hits_match_missed θ half] with L hmatch
  intro H D C M w χ a b A
  dsimp only
  intro hD hshift hY ha hb hA hsize hatom hgap hfourth
  let X := paperBlockStart half θ L
  let Y := paperBlockLength half θ L
  let P := primesInBlock X Y
  let W := primorial (smallRadiusCutoff L)
  let J : ℕ → Finset ℤ := fun c => H.filter (shiftGoodInClass W c)
  let z : ℕ → ℕ → ℝ := fun c n => fullSimplexDivisorWeight n M w χ L (J c)
  let hits : ℕ → ℕ → ℕ := fun c n => ((J c).filter (fun h => ((n:ℤ)+h).toNat.Prime)).card
  have hφ : 0 < (Nat.totient W:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (primorial_pos _)
  have hw : ∀ n ∈ P, 0 ≤ Real.log n/Y ∧ Real.log n/Y ≤ A/P.card := by
    intro n hn
    refine ⟨div_nonneg (Real.log_nonneg ?_) hY.le, hatom n hn⟩
    have hp : n.Prime := (Finset.mem_filter.mp hn).2
    exact_mod_cast hp.one_le
  have hzero : ∀ c ∈ C, ∀ n ∈ P, n%W=c → (hits c n=0 ↔ n ∉ coveredPrimes X Y H) := by
    intro c _ n hn hnmod
    exact hmatch H D hD hshift c n hn hnmod
  have hh := selected_classes_missed_fraction P C (fun n => n%W)
    (fun n => n ∉ coveredPrimes X Y H) (fun n => Real.log n/Y) z hits a b (Nat.totient W:ℝ) A
    ha hb hφ hA hsize hw hzero hgap hfourth
  have hset : P.filter (fun n => n ∉ coveredPrimes X Y H) = P \ coveredPrimes X Y H := by ext n; simp
  simpa only [hset] using hh

#print axioms paper_block_actual_moment_obstruction
end PrimeShifts
