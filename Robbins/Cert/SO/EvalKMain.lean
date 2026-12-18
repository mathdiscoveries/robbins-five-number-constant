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

public import Robbins.Cert.SO.EvalKStep
public import Robbins.Cert.SO.Sound

/-!
# The bound of a chain of checked second-order tables

`le_v_of_chainSO`: Theorem B (`le_v_of_tables`, Robbins/Cert/SO/Sound.lean) for the decoded tables of
a `ChainSO` (Robbins/Cert/SO/EvalKChain.lean).
-/

@[expose] public section

namespace Robbins.Cert.SO.K

open Robbins.Cert Robbins.Cert.K

/-- Theorem B for a chain of checked tables: `uh_1 (cnt_1, ..., cnt_1) / D ≤ v n`. -/
theorem le_v_of_chainSO (g : Grid) (hg : ok DS g = true) (d : ℕ) (hd1 : 1 ≤ d) (hd : g.m = d + 1)
    (L : List (List ℕ)) (hL : ChainSO g 1 L) :
    (uhOf d (L.getD 0 []) (fun _ => g.cnt 1) : ℝ) / DS ≤ Robbins.v g.n := by
  obtain ⟨-, -, hlast, hstep⟩ := chainSO_spec g hg d hd1 hd L 1 hL le_rfl
  have h := le_v_of_tables DS (by norm_num [DS]) g hg d (fun t => uhOf d (L.getD (t - 1) []))
    (fun t => sgOf d (L.getD (t - 1) [])) hlast (fun t ht1 ht k hk x hx => by
      have e : t + 1 - 1 = t - 1 + 1 := by omega
      simpa [e] using hstep t ht1 ht k hk x hx)
  simpa using h

end Robbins.Cert.SO.K
