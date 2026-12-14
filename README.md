# Covering Primes in an Interval by Shifts to Other Primes — Cumulative v2 (Lean 4)

Cumulative v2 formalization for [`PALOMAR-2026-12-03-000119`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000119&version=1), covering **all four numbered main theorems (Theorems 1–4)** of:

> Idris Ali Shaik, *"The minimum number of shifts of size at most $D$ covering a fixed proportion of primes in $(X, X + X^\theta]$ is of order $\log X / \log\log(D / \log X)$"* ([Zenodo 10.5281/zenodo.24682582](https://doi.org/10.5281/zenodo.24682582); strengthened draft `prime-siblings/DRAFT.md`, SHA-256 `68042c432246d9840d6dc3db41f45513b74f72f5bd827b0be03adc627abd271b`, commit `bf95039326c73a143ce3eb99e8fa2c2115acdd8d`).

## Selected Declarations (`comparator.json`)

### Preserved Registered v1 Interface (`4e0c2df`, verbatim)
- `PrimeShifts.minShiftCover_shortInterval_order`
- `PrimeShifts.minShiftCover_dyadic_order`
- `PrimeShifts.minShiftCover_sharp_fraction`

### Added Main Theorems (Theorems 1–4)
- `PrimeShifts.theorem_1_fixed_fraction_and_several_partner_covers`: unconditional fixed-fraction order, sharp signed and positive in-block coefficients, several-partner order `t log X / log log(D / (t log X))`, small-radius vanishing, and sharp lower coefficients.
- `PrimeShifts.theorem_2_complete_cover_grh`: complete in-block covering of order `(exp(-γ) + o(1)) (log X)² / log log X` at radius `R = X^(1/2 + o(1))` under the explicitly retained `DirichletGRH` hypothesis.
- `PrimeShifts.theorem_3_adaptive_obstruction_and_density_one`: adaptive composite-target obstruction, bounded-radius miss floor, necessary and sufficient density-one budget `B(X) = ω(log X / log log(D / log X))`, and quantitative/greedy fixed-budget bounds on `X^(3/4)` blocks.
- `PrimeShifts.theorem_4_common_list_poisson_partner_law`: uniform relative Poisson partner-count law and total-variation convergence to `Poisson(v)` for one common random primorial-multiple shift list.

## Dependencies and Proof Strategy

- **Toolchain:** `leanprover/lean4:v4.35.0` (strict Lean module mode across all `1,419` local files and all `794` GRH modules).
- **Challenge surface:** `Challenge.lean` (`336` lines, `27,041` bytes) imports `Mathlib` only (`"definition_names": []`, `7` deliberate theorem `sorry`s).
- **Solution dependencies:** `mathlib4@56a005855ea17e0b0958f73ec801ae140b0a1679`, `PrimeNumberTheoremAnd@2c476fa6441c607096d93c8fc7ac0a227a655dae`, and the Lean `v4.35.0` `module`-system port `shaikidris/grh-compact-module@64fc79cabad35b89e913a49e1a8de11bb5ed5766` of `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact`, Apache-2.0; Levent Alpöge's proof with Claude). Theorems 1, 3, and 4 discharge analytic prime-distribution inputs via `Main.riemannHypothesis` and `Main.LFunction_eq_zero_re`; Theorem 2 retains `(hg : DirichletGRH)` explicitly; the three v1 declarations remain verbatim.

## Local Multi-Kernel Verification (`LOCAL_VERIFICATION.md`)

On the verified local candidate build (`11,338` Lake jobs, `0` `sorry` in `Solution` and all local proof modules, `0` `source_requirements` issues):

- `leanexport Challenge` (v2): `339.012 MiB` (SHA-256 `e6284cc12c8a7dc6d09513ed5bd5f36bd9e2705b393fd35fe7a0a5fca278dcef`), `2m21s`, `4.24 GiB` peak RSS.
- `leanexport Solution` (v2): `5,083.732 MiB` (SHA-256 `4685166974376b56473e90c1b324ea32ffd6315bc30991d263fc28a2805ea832`), `8m27s`, `9.00 GiB` peak RSS.
- `lake comparator` (v2 `Challenge` ↔ v2 `Solution`): `exit 0` (`Your solution is okay!`), `26m00s`, `6.94 GiB` peak RSS.
- `lake comparator` (registered v1 `4e0c2df` `Challenge` ↔ v2 `Solution`): `exit 0` (`Your solution is okay!`), `25m41s`, `7.10 GiB` peak RSS.
- `con-ron --verified --jobs=1`: `exit 0` (`212,976` declarations accepted), `5m10s`, `7.05 GiB` peak RSS.
- `leanchecker-paranoid --from-export`: `exit 0` (accepted), `27m54s`, `7.65 GiB` peak RSS.
- `nanoda_bin` (advisory): `exit 0` (accepted), `8m31s`, `7.30 GiB` peak RSS.

Hosted Linux `palomar-standard-v1` rehearsal (`32 GiB` RAM, `5.5 h` budget) and independent human review remain pending.
