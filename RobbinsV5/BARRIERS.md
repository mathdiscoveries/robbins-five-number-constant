# Scope & Open Mathematical Boundaries (`RobbinsV5/BARRIERS.md`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## What Is Proved in Pure-Kernel Lean 4 (`2 of 2` Main Results; `5 of 5` Compared Theorems)

All 5 compared theorems specified in `Challenge.lean` (which intentionally holds 5
Palomar Comparator `sorry` placeholders by design) are proved in `Solution.lean` and the
`RobbinsV5` library in pure-kernel Lean 4 + Mathlib (`v4.35.0`, `0 sorry` in
`Solution.lean` and the `RobbinsV5` library, `0 native_decide`, standard axioms
`{propext, Classical.choice, Quot.sound}` only):

### Main results (`2 of 2`)

1. `RobbinsV5.v5_lower_certified`: `(106240375709 : ℝ) / 2 ^ 36 ≤ v 5` (`~ 1.54600094`),
   checked in the Lean 4 kernel (`decide +kernel`) across all 5 packed relaxation tables
   (4,352 states) and 13 step/terminal checks (`RobbinsV5/Cert/N5/*`), combined with the
   second-order soundness theorem `Robbins.Cert.SO.K.le_v_of_chainSO` (which rests on
   `Robbins.Cert.SO.le_v_of_tables`) vendored under `Robbins/` from the upstream Apache 2.0 library
   `mt0-svg/robbins-problem` (`01b5ac243000d1ba4a772628383f1d1ec03839b1`, tag `v1.1.0`).
2. `RobbinsV5.v_ge_five_lower`: `∀ n, 5 ≤ n → (106240375709 : ℝ) / 2 ^ 36 ≤ v n`
   (combining `v5_lower_certified` with the monotonicity `V(n) <= V(n + 1)` of Bruss and
   Ferguson (1993, Theorem 2), whose Lean 4 implementation is `Robbins.v_monotone` from
   `mt0-svg/robbins-problem`).

### Immediate arithmetic corollaries and base calibration (`3` auxiliary declarations)

3. `RobbinsV5.v5_lower_three_halves`: `(3 / 2 : ℝ) ≤ v 5` (immediate rational comparison
   `3 / 2 = 103079215104 / 2^36 < 106240375709 / 2^36` applied to `v5_lower_certified`).
4. `RobbinsV5.v_ge_five_three_halves`: `∀ n, 5 ≤ n → (3 / 2 : ℝ) ≤ v n` (same rational
   comparison applied to `v_ge_five_lower`).
5. `RobbinsV5.v_one_eq_one`: `v 1 = 1` (base calibration for one observation).

## What Is NOT Formalized in Lean 4 (Explicit Boundaries)

1. **Tighter Numerical Lower Bounds on `V(5)`:** The kernel-checked bound
   `L = 106240375709 / 2^36`, where `L > 1.54600094`, lies numerically above the exact
   four-observation value `V(4) ~ 1.493298` of Dendievel and Swan (2016), which is a
   published decimal and is not used in any Lean proof. It is numerically smaller than two
   previously reported numbers, neither of them certified: Bruss and Ferguson (1993) prove
   `W_5^(3) <= V(5)` for their truncated-loss value and separately report
   `W_5^(3) ~ 1.5509` (Table 3) from a floating-point computation without an error bound,
   and Mazzella (2026, Table 3) reports the Monte Carlo dual estimate `1.57056 +/- 0.00002`.
   Tightening the kernel-checked bound may require finer geometric grids (`rho < 1.3`) at higher
   kernel-verification cost.
2. **Upper Bound on `V(5)` and Exact Closed Form:** This Lean 4 library proves only lower
   bounds on `V(5)` (and `V(n)` for `n >= 5`) together with the calibration `V(1) = 1`; it
   does not prove a formal upper bound on `V(5)` or determine the exact numerical value of
   `V(5)` or the limiting Robbins constant `V = lim_{n -> ∞} V(n)`.
3. **Upstream Dependency Boundary:** The minimal reachable relaxation soundness framework
   (`Robbins.Cert.SO`, specifically `Robbins.Cert.SO.K.le_v_of_chainSO` resting on
   `Robbins.Cert.SO.le_v_of_tables`) and monotonicity theorem (`Robbins.v_monotone`) are
   vendored under `Robbins/` (47 modules ported to Lean 4.35 `module` syntax) from the
   Apache 2.0 repository `mt0-svg/robbins-problem`
   (`01b5ac243000d1ba4a772628383f1d1ec03839b1`, tag `v1.1.0`), whose kernel axioms are
   audited transitively whenever `#print axioms` inspects `RobbinsV5.v5_lower_certified` and
   `RobbinsV5.v_ge_five_lower`.
