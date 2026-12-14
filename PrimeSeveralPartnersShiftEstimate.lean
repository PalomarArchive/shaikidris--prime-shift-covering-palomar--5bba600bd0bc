module
public import PrimeSharpShiftEstimate
@[expose] public section

/-! # Sharp one-shift estimates on a general prescribed block -/

namespace PrimeShifts

open Filter Finset Real MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- Progression errors on the real-start power block, at each
fixed exponent below `θ - 1/2` and with every fixed logarithmic saving. -/
def PrescribedPrimeProgressionSaving (θ : ℝ) : Prop :=
  ∀ σ : ℝ, 0 < σ → σ < θ-1/2 → ∀ k : ℕ, ∀ᶠ L : ℝ in atTop,
    (∑ q ∈ squarefreeCorrelationModuli (paperCorrelationCutoff σ L),
      maxReducedProgressionError (primesInBlock (exp L) (exp (θ*L))) (exp (θ*L)) q) ≤
        exp (θ*L)/(2*L)^k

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

theorem exp_power_block_prime_data (θ L : ℝ)
    (p : ℕ) (hp : p ∈ primesInBlock (exp L) (exp (θ*L))) :
    p.Prime ∧ exp L ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp L + exp (θ*L) := by
  obtain ⟨hI,hPrime⟩ := mem_filter.mp hp
  have hlo : ((⌊exp L⌋₊:ℕ):ℝ)+1 ≤ p := by exact_mod_cast Nat.succ_le_iff.mpr (mem_Ioc.mp hI).1
  have hup : (p:ℝ) ≤ ⌊exp L+exp (θ*L)⌋₊ := by exact_mod_cast (mem_Ioc.mp hI).2
  exact ⟨hPrime,(Nat.lt_floor_add_one _).le.trans hlo,
    hup.trans (Nat.floor_le (by positivity))⟩

/-- The checked one-shift correlation and physical square, at a fixed
test radius with twice its support below the progression level. -/
theorem prescribed_oneShift_correlation_upper
    {θ : ℝ} (hθ : 1/2 < θ) (hθ₁ : θ ≤ 1) (hSource : PrescribedPrimeProgressionSaving θ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ+ρ < θ-1/2)
    (χ : ℝ → ℝ) (hχ : ∀ t, ρ < |t| → χ t=0) (hUnit : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1)
    (W : 𝓢((Fin 2 → ℝ), ℂ)) (hW : CorrelationDampedRep (squaredDivisorTest 2 χ) W)
    (hEnergy : 0 ≤ squaredCutoffEnergy χ)
    (hKernel : ∀ a : ℤ, (∫ y, W y * repeatedCoordinateKernel (fun _ : Fin 2 => a) y) =
      (squaredCutoffEnergy χ : ℂ))
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ a : ℤ, a ≠ 0 → (a.natAbs:ℝ) ≤ exp L →
      let N := ⌈exp (ρ*L)⌉₊
      let Y := exp (θ*L)
      divisorCorrelation (primesInBlock (exp L) Y) (boundedCorrelationTuples 2 (N*N))
        (fun _ => a) (fun d => χ (log (d 0)/L)*χ (log (d 1)/L))/Y ≤
        (‖∏' p : ℕ, singularPrimeFactor 2 (fun _ => a) p‖ * squaredCutoffEnergy χ + η)/L := by
  let σ := (ρ+ρ+(θ-1/2))/2
  let s := (σ+(θ-1/2))/2
  let τ := (s+1/2+θ)/2
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hs : σ < s := by dsimp [s,σ]; linarith
  have hgap : ρ+ρ < σ := by dsimp [σ]; linarith
  have hσ' : σ < θ-1/2 := by dsimp [σ]; linarith
  have hτ₀ : 0 < τ := by dsimp [τ,s]; linarith
  have hτ₁ : τ < θ := by dsimp [τ,s]; linarith
  have hmargin : s+1/2 < τ := by dsimp [τ,s]; linarith
  have hGeometry := real_full_correlation_geometry σ s θ τ hσ hs hτ₀ hτ₁ hθ₁ hmargin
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
  let Y := exp (θ*L)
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
    exp_power_block_prime_data θ L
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

private theorem prescribed_oneShift_cutoff_cost_small {θ ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < θ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, L^2*((⌈exp (ρ*L)⌉₊:ℝ)+1)/exp (θ*L) ≤ ε := by
  have h := (pow_mul_exp_neg_mul_tendsto_zero (show 0 < θ-ρ by linarith) 2).const_mul 3
  rw [mul_zero] at h
  filter_upwards [h.eventually (eventually_lt_nhds hε),eventually_ge_atTop (0:ℝ)] with L hh hL
  have hExp : 1 ≤ exp (ρ*L) := one_le_exp (mul_nonneg hρ.le hL)
  have hCeil := (Nat.ceil_lt_add_one (exp_pos (ρ*L)).le).le
  have hN : (⌈exp (ρ*L)⌉₊:ℝ)+1 ≤ 3*exp (ρ*L) := by linarith
  calc
    _ ≤ L^2*(3*exp (ρ*L))/exp (θ*L) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN (sq_nonneg L)) (exp_pos _).le
    _ = 3*(L^2*exp (-((θ-ρ)*L))) := by
      rw [show -( (θ-ρ)*L) = ρ*L-(θ*L) by ring,exp_sub]
      ring
    _ ≤ _ := hh.le

/-- Keep the singular factor for each signed shift before summing over a
list. The additive error is uniform through the start height. -/
theorem prescribed_oneShift_sharp_upper {θ : ℝ} (hθ : 1/2 < θ) (hθ₁ : θ ≤ 1)
    (hSource : PrescribedPrimeProgressionSaving θ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ a : ℤ, a ≠ 0 → (a.natAbs : ℝ) ≤ X →
      ((coveredPrimes X (X^θ) {a}).card : ℝ) * (log X)^2 / X^θ ≤
        (2/(θ-1/2)+ε) * ‖∏' p : ℕ, singularPrimeFactor 2 (fun _ => a) p‖ + ε := by
  let α := θ-1/2
  let A := 2/α
  let δ := min 1 (ε/(2*(A+2)))
  have hα : 0 < α := by dsimp [α]; linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδbound : δ*(2*(A+2)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let ρ := (A+δ)⁻¹
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ' : ρ+ρ < θ-1/2 := by
    change ρ+ρ < α
    rw [show ρ+ρ = 2/(A+δ) by dsimp [ρ]; ring]
    apply (div_lt_iff₀ (by positivity : 0 < A+δ)).mpr
    have h := mul_pos hα hδ
    have hcancel : α*A = 2 := by dsimp [A]; field_simp
    nlinarith only [h, hcancel]
  obtain ⟨χ,hχs,hAtZero,hCut,hUnit,hEnergy,hC,W,hW,hKernel⟩ :=
    exists_scaled_squaredDivisorCutoff ρ δ hρ (by linarith) hδ
  have hCorr := prescribed_oneShift_correlation_upper hθ hθ₁ hSource hρ hρ'
    χ hCut hUnit W hW hEnergy.le hKernel δ hδ
  have hsmall := prescribed_oneShift_cutoff_cost_small hρ (by linarith : ρ < θ) hδ
  have hL := tendsto_log_atTop
  filter_upwards [hL.eventually hCorr,hL.eventually hsmall,eventually_gt_atTop (1 : ℝ)]
    with X hCorrX hCost hX a ha haX
  let L := log X
  let Y := X^θ
  let N := ⌈exp (ρ*L)⌉₊
  let S := ‖∏' p : ℕ, singularPrimeFactor 2 (fun _ => a) p‖
  have hL₀ : 0 < L := log_pos hX
  have hX₀ : 0 < X := by linarith
  have hY₀ : 0 < Y := rpow_pos_of_pos hX₀ _
  have heX : exp L = X := exp_log hX₀
  have heY : exp (θ*L) = Y := by
    change exp (θ*log X) = X^θ
    rw [rpow_def_of_pos hX₀,mul_comm]
  have hN : 1 ≤ N := Nat.one_le_ceil_iff.mpr (exp_pos _)
  rw [heX,heY] at hCorrX
  rw [heY] at hCost
  have hPhys := log_mul_oneShift_hits_le_correlation_add_cutoff X Y N a χ ρ hX hN
    (by simpa [N,L] using Nat.le_ceil (exp (ρ*L))) hAtZero hCut
  have hActual := hCorrX a ha haX
  have hEnergy' : squaredCutoffEnergy χ ≤ (1+δ)*(A+δ) := by
    simpa [ρ,div_eq_mul_inv] using hC.le
  have hδ₂ : δ^2 ≤ δ := by nlinarith only [mul_le_mul_of_nonneg_left hδ₁ hδ.le]
  have hE : squaredCutoffEnergy χ ≤ A+ε := by
    nlinarith only [hEnergy',hδ₂,hδbound,mul_nonneg hA.le hδ.le,hδ.le]
  have hsmallErr : 2*δ ≤ ε := by
    nlinarith only [hδbound,mul_nonneg hA.le hδ.le,hδ.le]
  let corr := divisorCorrelation (primesInBlock X Y) (boundedCorrelationTuples 2 (N*N))
    (fun _ => a) (fun d => χ (log (d 0)/L)*χ (log (d 1)/L))
  have hp := mul_le_mul_of_nonneg_right hPhys (show 0 ≤ L/Y by positivity)
  have hp' : ((coveredPrimes X Y {a}).card : ℝ)*L^2/Y ≤
      (corr/Y)*L + L^2*((N : ℝ)+1)/Y := by
    convert hp using 1 <;> dsimp [L,corr] <;> ring
  have hcorr : (corr/Y)*L ≤ S*squaredCutoffEnergy χ+δ := (le_div_iff₀ hL₀).mp hActual
  have hmain := mul_le_mul_of_nonneg_left hE (show 0 ≤ S from norm_nonneg _)
  change L^2*((N:ℝ)+1)/Y ≤ δ at hCost
  change ((coveredPrimes X Y {a}).card : ℝ)*L^2/Y ≤ (A+ε)*S+ε
  linarith only [hp',hcorr,hmain,hCost,hsmallErr]

end PrimeShifts
