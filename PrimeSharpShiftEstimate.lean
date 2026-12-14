module
public import PrimeSharpShiftCutoff
public import PrimeSharpShiftPhysical
public import PrimeSharpShiftSingularMasked
public import CorrelationRealFull
public import SmallRadiusDivisorLevel
public import PrimorialErrorLimits
public import MomentAtomProgression
@[expose] public section

/-! # The three-quarter block's sharp one-shift hit bound -/

namespace PrimeShifts

open Filter Finset Real MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- Progression errors on the real-start three-quarter block, at each
fixed exponent below a quarter and with every fixed logarithmic saving. -/
def ThreeQuarterPrimeProgressionSaving : Prop :=
  ∀ σ : ℝ, 0 < σ → σ < 1/4 → ∀ k : ℕ, ∀ᶠ L : ℝ in atTop,
    (∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ L),
      maxReducedProgressionError (primesInBlock (exp L) (exp (3/4*L))) (exp (3/4*L)) q) ≤
        exp (3/4*L)/(2*L)^k

private theorem squaredDivisorTest_simplex {ρ σ : ℝ} {χ : ℝ → ℝ}
    (hgap : ρ+ρ < σ) (hχ : ∀ t, ρ < |t| → χ t=0) :
    ∀ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i,x i →
      squaredDivisorTest 2 χ (WithLp.toLp 2 x) = 0 := by
  intro x hx hs
  rw [Fin.sum_univ_two] at hs
  rw [squaredDivisorTest,cutoffTensor,Fin.prod_univ_two]
  change (χ (x 0):ℂ)*(χ (x 1):ℂ) = 0
  by_cases h0 : ρ < x 0
  · simp [hχ _ (by rwa [abs_of_nonneg (hx 0)])]
  · have h1 : ρ < x 1 := by linarith
    simp [hχ _ (by rwa [abs_of_nonneg (hx 1)])]

private theorem squaredDivisorTest_bound (χ : ℝ → ℝ) (hunit : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1)
    (L : ℝ) (d : Fin 2 → ℕ) : |χ (log (d 0)/L)*χ (log (d 1)/L)| ≤ 1 := by
  obtain ⟨h0,h0'⟩ := hunit (log (d 0)/L)
  obtain ⟨h1,h1'⟩ := hunit (log (d 1)/L)
  rw [abs_of_nonneg (mul_nonneg h0 h1)]
  simpa using mul_le_mul h0' h1' h1 (by norm_num : (0:ℝ) ≤ 1)

theorem exp_block_prime_data (L : ℝ)
    (p : ℕ) (hp : p ∈ primesInBlock (exp L) (exp (3/4*L))) :
    p.Prime ∧ exp L ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp L + exp (3/4*L) := by
  obtain ⟨hI,hPrime⟩ := mem_filter.mp hp
  have hlo : ((⌊exp L⌋₊:ℕ):ℝ)+1 ≤ p := by exact_mod_cast Nat.succ_le_iff.mpr (mem_Ioc.mp hI).1
  have hup : (p:ℝ) ≤ ⌊exp L+exp (3/4*L)⌋₊ := by exact_mod_cast (mem_Ioc.mp hI).2
  exact ⟨hPrime,(Nat.lt_floor_add_one _).le.trans hlo,
    hup.trans (Nat.floor_le (by positivity))⟩

/-- The checked one-shift correlation and physical square, at a fixed
test radius below one eighth of the logarithmic scale. -/
theorem threeQuarter_oneShift_correlation_upper
    (hSource : ThreeQuarterPrimeProgressionSaving) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1/8)
    (χ : ℝ → ℝ) (hχ : ∀ t, ρ < |t| → χ t=0) (hUnit : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1)
    (W : 𝓢((Fin 2 → ℝ), ℂ)) (hW : CorrelationDampedRep (squaredDivisorTest 2 χ) W)
    (hEnergy : 0 ≤ squaredCutoffEnergy χ)
    (hKernel : ∀ a : ℤ, (∫ y, W y * repeatedCoordinateKernel (fun _ : Fin 2 => a) y) =
      (squaredCutoffEnergy χ : ℂ))
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ a : ℤ, a ≠ 0 → (a.natAbs:ℝ) ≤ exp L →
      let N := ⌈exp (ρ*L)⌉₊
      let Y := exp (3/4*L)
      divisorCorrelation (primesInBlock (exp L) Y) (boundedCorrelationTuples 2 (N*N))
        (fun _ => a) (fun d => χ (log (d 0)/L)*χ (log (d 1)/L))/Y ≤
        (‖∏' p : ℕ, singularPrimeFactor 2 (fun _ => a) p‖ * squaredCutoffEnergy χ + η)/L := by
  let σ := (ρ+ρ+1/4)/2
  let s := (σ+1/4)/2
  let τ := (s+1/2+3/4)/2
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hs : σ < s := by dsimp [s,σ]; linarith
  have hgap : ρ+ρ < σ := by dsimp [σ]; linarith
  have hσ' : σ < 1/4 := by dsimp [σ]; linarith
  have hτ₀ : 0 < τ := by dsimp [τ,s]; positivity
  have hτ₁ : τ < 3/4 := by dsimp [τ,s]; linarith
  have hmargin : s+1/2 < τ := by dsimp [τ,s]; linarith
  have hGeometry := real_full_correlation_geometry σ s (3/4) τ hσ hs hτ₀ hτ₁ (by norm_num) hmargin
  obtain ⟨C,n,hC,hCorr⟩ := simplex_prime_correlation_given_weight
    (squaredDivisorTest 2 χ) W hW σ (squaredDivisorTest_simplex hgap hχ)
  obtain ⟨Cpoint,Cd,hCp,hCd,hWeighted⟩ := real_max_progression_error_weighted_saving 2
  have hError : Tendsto (fun L : ℝ => sqrt Cd / sqrt L + C*((log L)^n/sqrt L))
      atTop (𝓝 0) := by
    have h₁ : Tendsto (fun L : ℝ => sqrt Cd / sqrt L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
    simpa only [mul_zero,add_zero] using h₁.add ((tendsto_log_pow_div_sqrt n).const_mul C)
  filter_upwards [hGeometry,hCorr,hSource σ hσ hσ' (2*4+3+⌈((2:ℝ)^2)^2⌉₊),
    hError.eventually (eventually_lt_nhds hη),rounded_divisor_level_bounds ρ σ hρ hgap,
    eventually_ge_atTop (max 1 Cpoint)] with L hGeom hApply hSave hErr hCut hL a ha haX
  let N := ⌈exp (ρ*L)⌉₊
  let K := paperCorrelationCutoff σ L
  let Y := exp (3/4*L)
  let P := primesInBlock (exp L) Y
  let f (d : Fin 2 → ℕ) := χ (log (d 0)/L)*χ (log (d 1)/L)
  let h : Fin 2 → ℤ := fun _ => a
  let D : ℤ := (⌊exp L⌋₊:ℤ)
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hY : 0 < Y := exp_pos _
  obtain ⟨hK,hK₂,hKltX,hKY,hY₁,hlogK,hlogK',hTop⟩ := hGeom
  have hCeil : exp (σ*L) ≤ (K:ℝ) := Nat.le_ceil _
  have hDom : N*N ≤ K := by exact_mod_cast hCut.2.2.trans hCeil
  have hD : 1 ≤ D := by
    change (1:ℤ) ≤ ((⌊exp L⌋₊:ℕ):ℤ)
    have hX₁ : ((1:ℕ):ℝ) ≤ exp L := by simpa only [Nat.cast_one] using one_le_exp hL₀.le
    exact_mod_cast (Nat.le_floor hX₁ : 1 ≤ ⌊exp L⌋₊)
  have hDcap : (D:ℝ) ≤ exp L := by simpa [D] using Nat.floor_le (exp_pos L).le
  have haD : |a| ≤ D := by
    have hf : a.natAbs ≤ ⌊exp L⌋₊ := Nat.le_floor haX
    rw [← Int.natCast_natAbs]
    change ((a.natAbs:ℕ):ℤ) ≤ ((⌊exp L⌋₊:ℕ):ℤ)
    exact_mod_cast hf
  have hPrime : ∀ p ∈ P, p.Prime ∧ exp L ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp L+Y :=
    exp_block_prime_data L
  have hP : ∀ p ∈ P, p.Prime ∧ K < p := by
    intro p hp
    exact ⟨(hPrime p hp).1,Nat.cast_lt.mp (hKltX.trans_le (hPrime p hp).2.1)⟩
  let E := maxReducedProgressionError P Y
  have hE (q : ℕ) : 0 ≤ E q := maxReducedProgressionError_nonneg _ _ _
  have hPoint (q : ℕ) (_hq : q ∈ squarefreeCorrelationModuli K) (b : ℕ) (hb : b < q)
      (hcop : b.Coprime q) : |logPrimeResidue P q b-Y/q.totient| ≤ E q :=
    reduced_progression_error_le_max _ _ _ _ hb hcop
  have hF (d : Fin 2 → ℕ) :
      (f d:ℂ) = squaredDivisorTest 2 χ (WithLp.toLp 2 (fun i => log (d i)/L)) := by
    simp [f,squaredDivisorTest,cutoffTensor,Fin.prod_univ_two]
  have hRaw := hApply h D K P f Y 1 E hD hDcap (fun _ => ha) (fun _ => haD) hCeil hY zero_le_one hF
    (fun d _ => squaredDivisorTest_bound χ hUnit L d) hE hP hPoint
  have hWeighted' := hWeighted (exp L) Y K P (2*L) 4 (exp_pos _).le hY₁ hK₂ hlogK
    (by linarith) (by linarith [(le_max_right (1:ℝ) Cpoint).trans hL]) hlogK' hTop hKY hPrime hSave
  have hValues : (shiftValues h).card = 1 := constantShiftValues_card a
  have hScale : ‖(L:ℂ)^(-((shiftValues h).card:ℤ))‖ = 1/L := by
    simp [hValues,abs_of_pos hL₀,one_div]
  let S : ℂ := ∏' p : ℕ, singularPrimeFactor 2 h p
  have hMain :
      (((L:ℂ)^(-((shiftValues h).card:ℤ))*S)*(squaredCutoffEnergy χ:ℂ)).re ≤
        ‖S‖*squaredCutoffEnergy χ/L := by
    calc
      _ ≤ ‖((L:ℂ)^(-((shiftValues h).card:ℤ))*S)*(squaredCutoffEnergy χ:ℂ)‖ :=
        Complex.re_le_norm _
      _ = _ := by rw [norm_mul,norm_mul,hScale,Complex.norm_real,Real.norm_of_nonneg hEnergy]; ring
  change |divisorCorrelation P (boundedCorrelationTuples 2 K) h f/Y-
    (((L:ℂ)^(-((shiftValues h).card:ℤ))*S)*
      ∫ y, W y*repeatedCoordinateKernel h y).re| ≤ _ at hRaw
  rw [hKernel a,hScale,one_mul] at hRaw
  have hTail := inverse_power_tail_le_shift_scale h L hL₁
  rw [hScale] at hTail
  have hFour : (1:ℝ)/(2*L)^4 ≤ 1/L^4 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 4)
  have hWeightSmall : sqrt Cd/(2*L)^4 ≤ sqrt Cd*((1/L)/sqrt L) := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (hFour.trans hTail) (sqrt_nonneg Cd)
  have hsmall : sqrt Cd*((1/L)/sqrt L)+C*(log L)^n*((1/L)/sqrt L) ≤ η/L := by
    have hb := div_le_div_of_nonneg_right hErr.le hL₀.le
    convert hb using 1 <;> ring
  have hRemaining := (abs_le.mp hRaw).2
  have hEq := oneShift_sieve_correlation_cutoff_eq P N K a χ L ρ hL₀ hCut.1 hDom hχ
  change divisorCorrelation P (boundedCorrelationTuples 2 (N*N)) h f =
    divisorCorrelation P (boundedCorrelationTuples 2 K) h f at hEq
  change divisorCorrelation P (boundedCorrelationTuples 2 (N*N)) h f/Y ≤
    (‖S‖*squaredCutoffEnergy χ+η)/L
  rw [hEq,add_div]
  change (∑ q ∈ squarefreeCorrelationModuli K,
    (((2^2)^q.primeFactors.card:ℕ):ℝ)*E q)/Y ≤ _ at hWeighted'
  linarith only [hMain,hRemaining,hWeighted',hWeightSmall,hsmall]

theorem pow_mul_exp_neg_mul_tendsto_zero {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun L : ℝ => L^k * exp (-(c*L))) atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.const_mul_atTop hc)).const_mul ((c^k)⁻¹)
  rw [mul_zero] at h
  refine h.congr fun L => ?_
  simp only [Function.comp_def,mul_pow,id_eq]
  field_simp [hc.ne']

private theorem oneShift_cutoff_cost_small {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 3/4)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, L^2*((⌈exp (ρ*L)⌉₊:ℝ)+1)/exp (3/4*L) ≤ ε := by
  have h := (pow_mul_exp_neg_mul_tendsto_zero (show 0 < 3/4-ρ by linarith) 2).const_mul 3
  rw [mul_zero] at h
  filter_upwards [h.eventually (eventually_lt_nhds hε),eventually_ge_atTop (0:ℝ)] with L hh hL
  have hExp : 1 ≤ exp (ρ*L) := one_le_exp (mul_nonneg hρ.le hL)
  have hCeil := (Nat.ceil_lt_add_one (exp_pos (ρ*L)).le).le
  have hN : (⌈exp (ρ*L)⌉₊:ℝ)+1 ≤ 3*exp (ρ*L) := by linarith
  calc
    _ ≤ L^2*(3*exp (ρ*L))/exp (3/4*L) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN (sq_nonneg L)) (exp_pos _).le
    _ = 3*(L^2*exp (-((3/4-ρ)*L))) := by
      rw [show -( (3/4-ρ)*L) = ρ*L-(3/4*L) by ring,exp_sub]
      ring
    _ ≤ _ := hh.le

/-- Every nonzero signed shift of magnitude at most the block start
has at most the stated number of prime hits, with external targets included. -/
theorem threeQuarter_oneShift_sharp_upper (hSource : ThreeQuarterPrimeProgressionSaving)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ a : ℤ, a ≠ 0 → (a.natAbs:ℝ) ≤ exp L →
      ((coveredPrimes (exp L) (exp (3/4*L)) {a}).card:ℝ) ≤
        (8*exp eulerMascheroniConstant+ε)*(exp (3/4*L)*log L / L^2) := by
  let g := exp eulerMascheroniConstant
  let δ := min 1 (ε/(100*(g+1)))
  have hg : 0 < g := exp_pos _
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδbound : δ*(100*(g+1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let ρ := (8+δ)⁻¹
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ' : ρ < 1/8 := by
    dsimp [ρ]
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  obtain ⟨χ,hχs,hAtZero,hCut,hUnit,hEnergy,hC,W,hW,hKernel⟩ :=
    exists_scaled_squaredDivisorCutoff ρ δ hρ (by linarith) hδ
  have hCorr := threeQuarter_oneShift_correlation_upper hSource hρ hρ'
    χ hCut hUnit W hW hEnergy.le hKernel δ hδ
  have hSeries := tendsto_exp_atTop.eventually (oneShift_singularProduct_mertens_upper δ hδ)
  have hLog : ∀ᶠ L : ℝ in atTop, 1 ≤ log L :=
    tendsto_log_atTop.eventually_ge_atTop 1
  filter_upwards [hCorr,hSeries,oneShift_cutoff_cost_small hρ (by linarith) hδ,
    hLog,eventually_ge_atTop (1:ℝ)] with L hCorr hSeries hCost hA hL a ha haX
  let X := exp L
  let Y := exp (3/4*L)
  let P := coveredPrimes X Y {a}
  let N := ⌈exp (ρ*L)⌉₊
  let A := log L
  have hL₀ : 0 < L := by linarith
  have hX : 1 < X := by dsimp [X]; simpa using exp_lt_exp.mpr hL₀
  have hY : 0 < Y := exp_pos _
  have hN : 1 ≤ N := Nat.one_le_ceil_iff.mpr (exp_pos _)
  have hPhys := log_mul_oneShift_hits_le_correlation_add_cutoff X Y N a χ ρ hX hN
    (by simpa [X,N] using Nat.le_ceil (exp (ρ*L))) hAtZero hCut
  simp only [X,log_exp] at hPhys
  have hActual := hCorr a ha haX
  have hS : ‖∏' p : ℕ, singularPrimeFactor 2 (fun _ => a) p‖ ≤ (g+δ)*A := by
    simpa [g,A] using hSeries a ha haX
  have hMain := mul_le_mul_of_nonneg_right hS hEnergy.le
  have hCoeff : (g+δ)*squaredCutoffEnergy χ+2*δ ≤ 8*g+ε := by
    have hEnergy' : squaredCutoffEnergy χ ≤ (1+δ)*(8+δ) := by
      simpa [ρ,div_eq_mul_inv] using hC.le
    have hBound := mul_le_mul_of_nonneg_left hEnergy' (by positivity : 0 ≤ g+δ)
    have hδSq : δ^2 ≤ δ := by nlinarith [mul_le_mul_of_nonneg_left hδ₁ hδ.le]
    have hδCube : δ^3 ≤ δ := by
      nlinarith [mul_le_mul_of_nonneg_left hδSq hδ.le]
    have hδg : g*δ^2 ≤ g*δ := mul_le_mul_of_nonneg_left hδSq hg.le
    nlinarith only [hBound,hδSq,hδCube,hδg,hδbound,mul_nonneg hg.le hδ.le,hδ.le]
  have hTotal : (P.card:ℝ)*L^2/Y ≤ ((g+δ)*squaredCutoffEnergy χ+2*δ)*A := by
    have hPos : 0 ≤ L/Y := by positivity
    have hphys' := mul_le_mul_of_nonneg_right hPhys hPos
    have hcorr' := mul_le_mul_of_nonneg_right hActual hL₀.le
    have hδA : δ ≤ δ*A := by dsimp [A] at *; nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hA)]
    change L^2*((N:ℝ)+1)/Y ≤ δ at hCost
    let corr := divisorCorrelation (primesInBlock X Y) (boundedCorrelationTuples 2 (N*N))
      (fun _ => a) (fun d => χ (log (d 0)/L)*χ (log (d 1)/L))
    have hp' : (P.card:ℝ)*L^2/Y ≤ (corr/Y)*L + L^2*((N:ℝ)+1)/Y := by
      convert hphys' using 1 <;> ring
    have hc' : (corr/Y)*L ≤
        ‖∏' p : ℕ, singularPrimeFactor 2 (fun _ => a) p‖*squaredCutoffEnergy χ+δ :=
      (le_div_iff₀ hL₀).mp hActual
    have hm : (g+δ)*A*squaredCutoffEnergy χ = (g+δ)*squaredCutoffEnergy χ*A := by ring
    rw [hm] at hMain
    linarith only [hp',hc',hMain,hCost,hδA]
  have hA₀ : 0 ≤ A := by dsimp [A]; linarith
  have hFinal := hTotal.trans (mul_le_mul_of_nonneg_right hCoeff hA₀)
  calc
    _ ≤ ((8*g+ε)*A*Y)/L^2 := (le_div_iff₀ (sq_pos_of_pos hL₀)).mpr
      ((div_le_iff₀ hY).mp hFinal)
    _ = _ := by change _ = (8*g+ε)*(Y*A/L^2); ring

end PrimeShifts
