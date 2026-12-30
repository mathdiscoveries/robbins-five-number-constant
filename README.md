# RobbinsV5: A Kernel-Checked Lower Bound for Robbins' Problem at Five Observations

Lean 4 + Mathlib (`v4.35.0`) pure-kernel formalization proving the certified lower bound
`106240375709 / 2^36 <= V(5)` (approximately `1.54600094`) and its monotone extension
`106240375709 / 2^36 <= V(n)` for all `n >= 5` in Robbins' full-information
optimal-stopping problem, together with the arithmetic corollaries `3/2 <= V(5)` and
`3/2 <= V(n)` (`n >= 5`) and the base calibration `V(1) = 1`.

- **Author:** Tyler B. Hughes
- **Credit:** Generated and checked by AI systems.
- **Referee status:** No human mathematician has yet refereed the proof.
- **Coverage:** **2 of 2** main results (`v5_lower_certified`, `v_ge_five_lower`) and
  **5 of 5** compared theorems specified in `Challenge.lean` (which intentionally holds 5
  Palomar Comparator `sorry` placeholders by design) are proved in `Solution.lean` and the
  `RobbinsV5` library (`0 sorry` in `Solution.lean` and `RobbinsV5`, `0 native_decide`,
  standard Lean 4 axioms `{propext, Quot.sound, Classical.choice}` only; axiom audit of
  the 35 declarations explicitly listed in `RobbinsV5/Verify.lean`; Palomar Comparator
  will check `Solution.lean` against `Challenge.lean` after submission).
- **Numerical positioning & scope:** The certified bound is `L = 106240375709 / 2^36`,
  where `L > 1.54600094`. It is numerically smaller than the value `W_5^(3) ~ 1.5509` that
  Bruss and Ferguson (1993, Table 3) report, from a floating-point computation without an
  error bound, for a truncated-loss quantity that they prove satisfies `W_5^(3) <= V(5)`,
  and than Mazzella's (2026) Monte Carlo dual estimate `1.57056 +/- 0.00002`; its
  contribution is a formally kernel-checked certificate strictly
  exceeding the exact published value `V(4) ~ 1.493298` and `3/2` (see
  `RobbinsV5/BARRIERS.md`).

## Upstream Attribution

This package vendors and ports to Lean 4.35 `module` syntax (under `Robbins/`, retaining
all Apache 2.0 copyright, modification, and `NOTICE` attributions) the minimal reachable
modules from [`mt0-svg/robbins-problem`](https://github.com/mt0-svg/robbins-problem)
(Apache 2.0, commit `01b5ac243000d1ba4a772628383f1d1ec03839b1`, tag `v1.1.0`, Zenodo
[`10.5281/zenodo.23124501`](https://doi.org/10.5281/zenodo.23124501)) providing the
second-order relaxation soundness framework (`Robbins.Cert.SO.K.le_v_of_chainSO`,
resting on `Robbins.Cert.SO.le_v_of_tables`) and monotonicity (`Robbins.v_monotone`), and
adapts its `Robbins/Statement.lean` definitions into pure term mode under
`RobbinsV5/Defs.lean` and `Challenge.lean` with an explicit kernel-checked equivalence
(`RobbinsV5.v_eq_robbins_v`).

## Modules

| Module | Contents |
|---|---|
| `Challenge.lean` | Self-contained `Mathlib`-only specification of `RobbinsV5.v` and the 5 Palomar-compared theorems (`sorry` stubs). |
| `RobbinsV5/Defs.lean` | Pure term-mode public specification definitions shared verbatim with `Challenge.lean`. |
| `Robbins/*` | Minimal reachable Apache 2.0 soundness and monotonicity modules vendored from `mt0-svg/robbins-problem@01b5ac2430` (`v1.1.0`) and ported to Lean 4.35 `module` syntax (47 files). |
| `RobbinsV5/Cert/N5/*` | 21 kernel-checked (`decide +kernel`) certificate modules for `n = 5, m = 4, rho = 1.3, q = 1`, window `[0.35, 14]` (11 global points, 4,352 states): `Grid`, `Data/T0001..T0005`, `Step/S0001_00..S0005`, `Chain`, and `Final` (`le_v : 106240375709 / 2^36 <= Robbins.v 5`). |
| `RobbinsV5/Bridge.lean` | Bijection `RobbinsV5.ruleEquiv`, exact equivalence `RobbinsV5.v_eq_robbins_v`, base calibration `v_one_eq_one`, and proofs of all 5 compared theorems. |
| `RobbinsV5/Sanity.lean` | 2 binder-satisfiability witnesses (`∃ n, 5 ≤ n ∧ True`) plus 14 elementary affirmative/negative sanity checks on the 7 specification definitions. |
| `RobbinsV5/Verify.lean` | `#print axioms` gate across the 35 declarations explicitly listed from `RobbinsV5` and `RobbinsV5.Cert.N5`. |
| `Solution.lean` | Pure re-export of `RobbinsV5` for Palomar Comparator. |

## Building & Checking

```bash
lake exe cache get
lake build RobbinsV5 Challenge Solution RobbinsV5.Verify RobbinsV5.Sanity
```

## Prior Work and References

- H. Robbins (1991), *Remarks on the secretary problem*, American Journal of Mathematical and Management Sciences 11(1–2), 25–37, `doi:10.1080/01966324.1991.10737295`.
- F. T. Bruss and T. S. Ferguson (1993), *Minimizing the expected rank with full information*, Journal of Applied Probability 30(3), 616–626, `doi:10.2307/3214770`.
- D. Assaf and E. Samuel-Cahn (1996), *The secretary problem: minimizing the expected rank with I.I.D. random variables*, Advances in Applied Probability 28(3), 828–852, `doi:10.2307/1428183`.
- F. T. Bruss and T. S. Ferguson (1996), *Half-prophets and Robbins' problem of minimizing the expected rank*, in *Athens Conference on Applied Probability and Time Series Analysis*, Vol. I, Lecture Notes in Statistics 114, Springer, 1–17, `doi:10.1007/978-1-4612-0749-8_1`.
- F. T. Bruss (2005), *What is known about Robbins' problem?*, Journal of Applied Probability 42(1), 108–120, `doi:10.1239/jap/1110381374`.
- F. T. Bruss and Y. C. Swan (2009), *A continuous-time approach to Robbins' problem of minimizing the expected rank*, Journal of Applied Probability 46(1), 1–18, `doi:10.1239/jap/1238592113`.
- A. Gnedin and A. Iksanov (2011), *Moments of random sums and Robbins' problem of optimal stopping*, Journal of Applied Probability 48(4), 1197–1199, `doi:10.1239/jap/1324046028`.
- R. Dendievel and Y. Swan (2016), *One step further: an explicit solution to Robbins' problem when n = 4*, Mathematica Applicanda 44(1), 135–148, `doi:10.14708/ma.v44i1.1138`, `arXiv:1601.07949`.
- M. Meier and L. Sögner (2017), *A new strategy for Robbins' problem of optimal stopping*, Journal of Applied Probability 54(1), 331–336, `doi:10.1017/jpr.2016.103`.
- L. Brice, F. T. Bruss, A. Majumdar, and J.-F. Raskin (2026), *Algorithms for Robbins' problem using Markov decision processes*, `arXiv:2608.27419`.
- A. Gnedin and M. C. S. Carreira (2026), *Robbins' minimum rank problem*, `arXiv:2612.20230`.
- A. Goldenshluger and Y. Malinovsky (2026), *On optimal stopping problems with full information and rank-dependent reward*, `arXiv:2610.33701`.
- C. Mazzella (2026), *New bounds for Robbins' problem via exact policy improvement and martingale duality* (v2), Zenodo `doi:10.5281/zenodo.23899928`.
- sinana (2026), *Robbins' problem: thresholds, an integral formula and the finite-sample correction* (v1.2), Zenodo `doi:10.5281/zenodo.25266731`.
- mt0-svg (2026), *The value of Robbins' problem is larger than 2* (v1.1.0), Zenodo `doi:10.5281/zenodo.23124501`.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
