module
public import LargeRadiusHalfPrimeMass
public import SmallRadiusRealBridge
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Doubling a large radius increases its double-logarithmic budget
factor by at most a factor of two. -/
theorem large_radius_double_log_le (L d d' : ℝ)
    (hL : Real.exp (Real.exp 1) ≤ L) (hd : L^2 ≤ d)
    (hd' : L^2 ≤ d') (hup : d' ≤ 2*d) :
    0 < Real.log (Real.log (d/L)) ∧
    0 < Real.log (Real.log (d'/L)) ∧
    Real.log (Real.log (d'/L)) ≤ 2*Real.log (Real.log (d/L)) := by
  have hLpos : 0 < L := (Real.exp_pos _).trans_le hL
  have hLone : 1 ≤ L := by
    have hh := Real.add_one_le_exp (Real.exp 1)
    have he := Real.exp_pos 1
    linarith
  have hdpos : 0 < d := (sq_pos_of_pos hLpos).trans_le hd
  have hd'pos : 0 < d' := (sq_pos_of_pos hLpos).trans_le hd'
  have hratio : L ≤ d/L := (le_div_iff₀ hLpos).2 (by nlinarith)
  have hratio' : L ≤ d'/L := (le_div_iff₀ hLpos).2 (by nlinarith)
  have hlogL : Real.exp 1 ≤ Real.log L := by
    have hh := Real.log_le_log (Real.exp_pos _) hL
    simpa only [Real.log_exp] using hh
  have hlog : Real.exp 1 ≤ Real.log (d/L) := hlogL.trans (Real.log_le_log hLpos hratio)
  have hlog' : Real.exp 1 ≤ Real.log (d'/L) := hlogL.trans (Real.log_le_log hLpos hratio')
  have hlogpos : 0 < Real.log (d/L) := (Real.exp_pos _).trans_le hlog
  have hlogpos' : 0 < Real.log (d'/L) := (Real.exp_pos _).trans_le hlog'
  have hdouble : 1 ≤ Real.log (Real.log (d/L)) := by
    have hh := Real.log_le_log (Real.exp_pos _) hlog
    simpa only [Real.log_exp] using hh
  have hdouble' : 1 ≤ Real.log (Real.log (d'/L)) := by
    have hh := Real.log_le_log (Real.exp_pos _) hlog'
    simpa only [Real.log_exp] using hh
  have hlog2 : Real.log (2:ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hratio2 : d'/L ≤ 2*(d/L) := by
    have hh := div_le_div_of_nonneg_right hup hLpos.le
    convert hh using 1 <;> ring
  have hfirst : Real.log (d'/L) ≤ 2*Real.log (d/L) := by
    have hh := Real.log_le_log (div_pos hd'pos hLpos) hratio2
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt (div_pos hdpos hLpos))] at hh
    have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    linarith
  have hsecond := Real.log_le_log hlogpos' hfirst
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt hlogpos)] at hsecond
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Round a real large radius upward just enough to meet L² while
remaining within X, and retain every integer shift of the original radius. -/
theorem large_radius_integer_envelope (d : ℝ → ℝ)
    (hd : ∀ᶠ L : ℝ in atTop, L^2 ≤ d L ∧ d L ≤ Real.exp L) :
    ∀ᶠ L : ℝ in atTop,
      let R : ℕ := max (⌊d L⌋₊) (⌈L^2⌉₊)
      L^2 ≤ (R:ℝ) ∧ (R:ℝ) ≤ Real.exp L ∧
      (⌊d L⌋₊:ℝ) ≤ R ∧ (R:ℝ) ≤ 2*d L := by
  filter_upwards [hd,(Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℝ)] with L hd he hL
  let R : ℕ := max (⌊d L⌋₊) (⌈L^2⌉₊)
  have hLpos : 0 < L := by linarith
  have hdpos : 0 ≤ d L := le_trans (sq_nonneg _) hd.1
  have hd1 : 1 ≤ d L := by nlinarith
  have hceil : ((⌈L^2⌉₊:ℕ):ℝ) ≤ L^2+1 := (Nat.ceil_lt_add_one (sq_nonneg _)).le
  have hfloor : ((⌊d L⌋₊:ℕ):ℝ) ≤ d L := Nat.floor_le hdpos
  have hexp : 2*L^2 ≤ Real.exp L := (le_div_iff₀ (sq_pos_of_pos hLpos)).mp he
  have hupper : (R:ℝ) ≤ Real.exp L := by
    dsimp [R]
    rw [Nat.cast_max]
    apply max_le
    · exact hfloor.trans hd.2
    · nlinarith
  have htwo : (R:ℝ) ≤ 2*d L := by
    dsimp [R]
    rw [Nat.cast_max]
    apply max_le <;> linarith
  refine ⟨?_,hupper,?_,htwo⟩
  · have hh : (⌈L^2⌉₊:ℕ) ≤ R := le_max_right _ _
    have hr : ((⌈L^2⌉₊:ℕ):ℝ) ≤ R := by exact_mod_cast hh
    exact (Nat.le_ceil (L^2)).trans hr
  · have hh : (⌊d L⌋₊:ℕ) ≤ R := le_max_left _ _
    exact_mod_cast hh

/-- The uniform full-block obstruction extends to real radii by an
integer envelope, with a harmless factor two in the budget constant. -/
theorem full_block_large_real_radius_obstruction
    (ρ σ θ τ B : ℝ) (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ)
    (hθ : θ ≤ 1) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ+1/2 < τ) (hB : 0 ≤ B)
    (d : ℝ → ℝ) (hd : ∀ᶠ L : ℝ in atTop, L^2 ≤ d L ∧ d L ≤ Real.exp L)
    (hReal4 : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (ρ*L)⌉₊)^4),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^T) atTop (𝓝 0))
    (hFull : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli 1,
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) / Real.exp (θ*L)) * L^0) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      AdmissibleShifts (d L) H →
      (H.card:ℝ) ≤ B*L / Real.log (Real.log (d L/L)) →
      δ ≤ (((primesInBlock (Real.exp L) (Real.exp (θ*L))) \ coveredPrimes (Real.exp L) (Real.exp (θ*L)) H).card:ℝ) /
          (primesInBlock (Real.exp L) (Real.exp (θ*L))).card := by
  let R : ℝ → ℕ := fun L => max (⌊d L⌋₊) (⌈L^2⌉₊)
  let D : ℝ → ℤ := fun L => (R L:ℤ)
  have henv := large_radius_integer_envelope d hd
  have hD : ∀ᶠ L : ℝ in atTop, L^2 ≤ (D L:ℝ) ∧ (D L:ℝ) ≤ Real.exp L := by
    filter_upwards [henv] with L h
    exact ⟨by simpa [D,R] using h.1,by simpa [D,R] using h.2.1⟩
  obtain ⟨δ,hδ,hbound⟩ := full_block_uniform_from_distribution_savings ρ σ θ τ (2*B)
    hρ hgap hθ hτ hτθ hmargin (by positivity) D hD hReal4 hFull
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hbound,henv,hd,eventually_ge_atTop (Real.exp (Real.exp 1)),
    eventually_ge_atTop (1:ℝ)] with L hboundL he hdL hlarge hL H hH hb
  have hd0 : 0 ≤ d L := le_trans (sq_nonneg _) hdL.1
  have hR : L^2 ≤ (R L:ℝ) ∧ (R L:ℝ) ≤ 2*d L := ⟨he.1,he.2.2.2⟩
  obtain ⟨hgold,hgnew,hcomp⟩ := large_radius_double_log_le L (d L) (R L) hlarge hdL.1 hR.1 hR.2
  apply hboundL H
  · intro a ha
    have hh := admissible_natAbs_bound (d L) hd0 H hH a ha
    refine ⟨hh.1,?_⟩
    have hfloor : (a.natAbs:ℝ) ≤ R L := by
      have hh' : a.natAbs ≤ ⌊d L⌋₊ := hh.2
      have hf : (a.natAbs:ℝ) ≤ (⌊d L⌋₊:ℝ) := by exact_mod_cast hh'
      exact hf.trans he.2.2.1
    have hn : a.natAbs ≤ R L := by exact_mod_cast hfloor
    have hi : (a.natAbs:ℤ) ≤ (R L:ℤ) := Int.ofNat_le.mpr hn
    simpa only [D,Int.natCast_natAbs] using hi
  · have hcard : (0:ℝ) ≤ H.card := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcomp hcard
    have hbudget' := (le_div_iff₀ hgold).mp hb
    apply (le_div_iff₀ hgnew).2
    change (H.card:ℝ)*Real.log (Real.log ((R L:ℝ)/L)) ≤ (2*B)*L
    nlinarith

#print axioms full_block_large_real_radius_obstruction
#print axioms large_radius_integer_envelope
#print axioms large_radius_double_log_le
end PrimeShifts
