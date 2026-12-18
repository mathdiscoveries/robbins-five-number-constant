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

public import Robbins.Cert.Spec

/-!
# Grid admissibility predicate `Robbins.Cert.SO.ok`

Zero-theorem definition header split out from `Robbins/Cert/SO/Spec.lean`
(preserving exact namespace `Robbins.Cert.SO`).
-/

@[expose] public section

namespace Robbins.Cert.SO

open Robbins.Cert

/-- The data conditions of section 1: `1 ≤ m`, `2 ≤ n`, `gpt` strictly increasing in `(0, D)`,
`n` start values, nondecreasing, and `cnt_t ≥ 1` for `t = 1, ..., n`. -/
def ok (D : ℕ) (g : Grid) : Bool :=
  1 ≤ g.m && 2 ≤ g.n && strictInc 0 g.gpt && g.gpt.all (· < D) && g.start.length == g.n &&
    nondec 0 g.start && (List.range g.n).all fun t => 1 ≤ g.cnt (t + 1)

end Robbins.Cert.SO
