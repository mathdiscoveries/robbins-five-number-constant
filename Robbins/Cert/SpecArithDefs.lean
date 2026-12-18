/-
Copyright (c) 2026 mt0-svg (mt0-svg/robbins-problem, commit 01b5ac243000d1ba4a772628383f1d1ec03839b1, Apache-2.0).
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg, Tyler B. Hughes

Notice of modifications: Vendored and ported to Lean 4.35 module syntax
(with targeted Mathlib imports) by AI systems under Tyler B. Hughes's direction from
`mt0-svg/robbins-problem` (Apache 2.0, v1.1.0,
commit `01b5ac243000d1ba4a772628383f1d1ec03839b1`,
https://doi.org/10.5281/zenodo.23124501).
-/
module

public import Robbins.Cert.Grid

/-!
# Definitions of first-order certificate arithmetic (`Epen`, `jcell`, `condT`, `tailT`)

Zero-theorem definition header split out from `Robbins/Cert/SpecArith.lean`
(preserving exact namespace `Robbins.Cert`).
-/

@[expose] public section

namespace Robbins.Cert

/-- The penalty table at a point of value `z`: `Epen z r = E_{n-r}[z]`. -/
def Epen (z : Nat) : Nat → Nat
  | 0 => D
  | r + 1 => Epen z r * (D - z) / D

/-- The cell integral (section 4.3 of the format), units `2 ^ -81`. -/
def jcell (r a b alpha C : Nat) : Nat :=
  let S := 2 * D * alpha * (b - a) + r * (b * b - a * a)
  if alpha * D + r * b ≤ C then S
  else if C ≤ alpha * D + r * a then 2 * (b - a) * C
  else
    let F := alpha * D + r * b - C
    S - (F * F + r - 1) / r

/-- Condition (T) at `X`: `U + EX + r ≤ (1 + m) D + r X`. -/
def condT (r m U EX X : Nat) : Bool :=
  U + EX + r ≤ (1 + m) * D + r * X

/-- The tail term: `floor (2 D E1X / (r + 1)) + 2 (D - X) U` if `X < D` and (T) holds, else `0`. -/
def tailT (r m U X EX E1X : Nat) : Nat :=
  if X < D && condT r m U EX X then 2 * D * E1X / (r + 1) + 2 * (D - X) * U else 0

end Robbins.Cert
