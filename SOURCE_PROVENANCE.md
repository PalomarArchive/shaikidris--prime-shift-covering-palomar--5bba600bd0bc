# Source and Dependency Provenance (`prime-shift-covering-palomar`, Cumulative v2)

| Role | Repository | Commit |
| --- | --- | --- |
| Authoritative substantive Lean source | `shaikidris/prime-shift-covering-palomar` | Branch `v2-cumulative` (`1,419` `.lean` files) |
| Registered v1 baseline | `PALOMAR-2026-12-03-000119` v1 | `4e0c2dfa46c247ce74a5c246743335a2a0995da9` (`registry_correction: null`) |
| Earlier editions | [Zenodo v1.0](https://doi.org/10.5281/zenodo.24682582) and [Zenodo v1.1](https://doi.org/10.5281/zenodo.24746880) | Fixed-fraction results |
| Strengthened manuscript | Author's manuscript of 12 December 2026, Theorems 1–4 | `bf95039326c73a143ce3eb99e8fa2c2115acdd8d` contains the manuscript with SHA-256 `68042c432246d9840d6dc3db41f45513b74f72f5bd827b0be03adc627abd271b` |
| Earlier verification of the cumulative proofs | [Source used in the Linux rehearsal](https://github.com/shaikidris/prime-shift-covering-palomar/tree/525b6cd41d2174b62a2285d8fb2c0d63f7346ee5) | [Run 49242420441](https://github.com/shaikidris/prime-shift-covering-palomar/actions/runs/49242420441) |
| Trusted Challenge dependency | `leanprover-community/mathlib4` | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Solution analytic dependency | `AlexKontorovich/PrimeNumberTheoremAnd` | `2c476fa6441c607096d93c8fc7ac0a227a655dae` |
| Solution critical-line dependency (module port) | `shaikidris/grh-compact-module` (port of `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0) | `64fc79cabad35b89e913a49e1a8de11bb5ed5766` |

- The five definitions in `PrimeShifts/Definitions.lean` support the three registered statements in `PrimeRegisteredTheoremOne.lean`. A separate Comparator run checked the cumulative solution against the registered v1 Challenge. The statement types are preserved. The accompanying explanations have been revised.
- Shared v2 definitions containing abstracted numeric-literal proof terms (`DirichletGRH`, `progressionMain`, `CompleteProgressionEstimate`, `partnerTotalVariation`) and the helper theorem `quantitativeLargestPrimorial_exists` are consolidated in `PrimeShifts/ChallengeDefs.lean` matching `Challenge.lean` verbatim.
- `SubmissionAudit.lean` is a separate target for checking axioms and proof dependencies.
