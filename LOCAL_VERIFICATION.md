# Local Verification Record (Prime Shifts Cumulative v2, `PALOMAR-2026-12-03-000119`)

These measurements describe the local proof build preceding [the original cumulative
snapshot](https://github.com/shaikidris/prime-shift-covering-palomar/tree/525b6cd41d2174b62a2285d8fb2c0d63f7346ee5).
The export digests below belong to that build. Each revised snapshot has its own verification evidence.

- **Date:** 2026-12-14 (macOS `arm64-apple-darwin24.6.0`, `24 GiB` RAM, Lean `v4.35.0` commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`).
- **Build:** `lake build Challenge Solution SubmissionAudit` (`11,338` jobs, `EXIT=0`, `0` `sorry` in `Solution` and proof modules).
- **Axioms (`SubmissionAudit.lean`):** All seven selected declarations depend strictly on `[propext, Classical.choice, Quot.sound]`; `0` `Lean.ofReduceBool`; `0` `._proof_` terms in compared theorem types.
- **Palomar source check (`PalomarSubmission@e54accd4` `source_requirements`):** `1,419` local `.lean` files + `794` GRH `.lean` files, `0` issues.
- The local build used a path dependency for `grh-compact-module` at `64fc79cabad35b89e913a49e1a8de11bb5ed5766`. The [Linux rehearsal of that snapshot](https://github.com/shaikidris/prime-shift-covering-palomar/actions/runs/49242420441) passed using the corresponding Git dependency.

| Stage | Exit | Export Size | Export SHA-256 | Wall Time | Peak RSS |
| --- | --- | --- | --- | --- | --- |
| `leanexport Challenge` (v2, 7 decls) | `0` | `339.012 MiB` | `e6284cc12c8a7dc6d09513ed5bd5f36bd9e2705b393fd35fe7a0a5fca278dcef` | `141.4s` | `4.24 GiB` |
| `leanexport Solution` (v2 + GRH) | `0` | `5,083.732 MiB` | `4685166974376b56473e90c1b324ea32ffd6315bc30991d263fc28a2805ea832` | `507.5s` | `9.00 GiB` |
| `lake comparator` (v2 `Challenge` ↔ v2 `Solution`) | `0` | — | — | `1,560.0s` | `6.94 GiB` |
| `lake comparator` (v1 `4e0c2df` `Challenge` ↔ v2 `Solution`) | `0` | `67.552 MiB` v1 | `9dba3b7e667a709e166e67aa0a894a9ed5c5cb4281ad02e794538b66fec5df36` | `1,540.7s` | `7.10 GiB` |
| `con-ron --verified --jobs=1` | `0` | `212,976` decls | — | `309.5s` | `7.05 GiB` |
| `leanchecker-paranoid --from-export` | `0` | — | — | `1,674.3s` | `7.65 GiB` |
| `nanoda_bin` (advisory) | `0` | — | — | `511.1s` | `7.30 GiB` |
