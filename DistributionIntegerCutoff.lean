module
public import DistributionIntegerGeometry
public import DistributionRealLogLoss
@[expose] public section
namespace PrimeShifts
open Filter
open scoped Topology

/-- The target pure-power cutoff is eventually below the source's
logarithmically reduced cutoff at the integer scale floor(2 exp L). -/
theorem target_cutoff_le_integer_source (σ ψ B : ℝ)
    (hσ : 0 < σ) (hgap : σ < ψ) (hB : 0 ≤ B) :
    ∀ᶠ L : ℝ in atTop,
      ⌈Real.exp (σ*L)⌉₊ ≤
        ⌊((⌊2*Real.exp L⌋₊:ℕ):ℝ)^ψ /
          (Real.log ((⌊2*Real.exp L⌋₊:ℕ):ℝ))^B⌋₊ := by
  let s := (σ+ψ)/2
  have hs : 0 < s := by dsimp [s]; linarith
  have hsψ : s < ψ := by dsimp [s]; linarith
  have hσs : σ < s := by dsimp [s]; linarith
  have hgeom := integer_source_full_half_geometry (1/2) (by norm_num) (by norm_num)
  have hloglo : ∀ᶠ L : ℝ in atTop, L ≤ Real.log ((⌊2*Real.exp L⌋₊:ℕ):ℝ) := by
    filter_upwards [hgeom] with L hg
    exact hg.2.2.2.2.2.2.2.2.1
  have hshift : Tendsto (fun L : ℝ => Real.log ((⌊2*Real.exp L⌋₊:ℕ):ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hloglo tendsto_id
  have hevent := hshift.eventually (strict_exponent_absorbs_real_log_cutoff s ψ B hs hsψ hB)
  filter_upwards [hevent,hgeom,eventually_ge_atTop (0:ℝ)] with L hcut hg hL
  let T : ℝ := (⌊2*Real.exp L⌋₊:ℕ)
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos L) hg.2.1
  have harg : σ*L ≤ s*Real.log T := by nlinarith [hg.2.2.2.2.2.2.2.2.1]
  have hceil : ⌈Real.exp (σ*L)⌉₊ ≤ ⌈Real.exp (s*Real.log T)⌉₊ :=
    Nat.ceil_mono (Real.exp_le_exp.mpr harg)
  have hpow : T^ψ = Real.exp (ψ*Real.log T) := by
    rw [Real.rpow_def_of_pos hTpos]
    congr 1
    ring
  change ⌈Real.exp (σ*L)⌉₊ ≤ ⌊T^ψ / (Real.log T)^B⌋₊
  rw [hpow]
  exact hceil.trans hcut

#print axioms target_cutoff_le_integer_source
end PrimeShifts
