/-
Copyright (c) 2026 mt0-svg (mt0-svg/robbins-problem, Apache-2.0).
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

Notice of modifications: Adapted by Tyler B. Hughes from
`Robbins/Statement.lean` in `mt0-svg/robbins-problem` (Apache 2.0,
commit `01b5ac243000d1ba4a772628383f1d1ec03839b1`,
https://doi.org/10.5281/zenodo.23124501) into pure term mode under
namespace `RobbinsV5` with the five `V(5)` / `V(n)` challenge statements.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Palomar Challenge: Certified Lower Bound on Robbins' 5-Number Constant `V(5)`

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Self-contained definitions of Robbins' full-information optimal-stopping problem for
minimizing expected rank over `n` i.i.d. `Uniform[0, 1]` observations, followed by the
5 Palomar-compared theorem specifications (`sorry` placeholders intentionally kept here
and proved in `Solution.lean` / `RobbinsV5`).

Scope note: this Lean 4 package formalizes the unconditional lower bound
`106240375709 / 2^36 <= V(5)` (where `106240375709 / 2^36 > 1.54600094`), its corollary
`3 / 2 <= V(5)`, their monotonicity extension to all `n >= 5`, and the base calibration
`V(1) = 1`. No upper bound on `V(5)` is formalized.
-/

@[expose] public section

namespace RobbinsV5

open MeasureTheory

/-- The uniform distribution on `[0, 1]`, Lebesgue measure restricted to `[0, 1]`,
is a probability measure. -/
instance isProbabilityMeasure_unitInterval :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

/-- The law of `n` values: independent, each uniform on `[0, 1]`. -/
noncomputable def law (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => volume.restrict (Set.Icc (0 : ℝ) 1)

instance isProbabilityMeasure_law (n : ℕ) : IsProbabilityMeasure (law n) := by
  unfold law
  infer_instance

/-- The values seen up to time `t` included: `x 0, ..., x t`. -/
def history {n : ℕ} (x : Fin n → ℝ) (t : Fin n) : Fin (t + 1) → ℝ :=
  fun s => x (Fin.castLE t.isLt s)

/-- A stopping rule for `n` values: for each time `t`, a measurable set of histories
`x 0, ..., x t` on which the rule stops at `t`. -/
structure Rule (n : ℕ) where
  /-- The histories up to time `t` on which the rule stops at time `t`. -/
  stopSet : (t : Fin n) → Set (Fin (t + 1) → ℝ)
  /-- Each stop set is measurable. -/
  measurableSet_stopSet : ∀ t, MeasurableSet (stopSet t)

/-- There are rules (for instance the rule that never stops before the last time). -/
instance nonempty_rule (n : ℕ) : Nonempty (Rule n) :=
  ⟨⟨fun _ => ∅, fun _ => MeasurableSet.empty⟩⟩

open Classical in
/-- The time selected by the rule `r` on the values `x`: the first time `t` whose history
is in the stop set of `t`, and the last time `n` if there is none. -/
noncomputable def Rule.time {n : ℕ} (r : Rule (n + 1)) (x : Fin (n + 1) → ℝ) : Fin (n + 1) :=
  (Finset.univ.filter fun t => history x t ∈ r.stopSet t ∨ t = Fin.last n).min'
    ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ (Fin.last n), Or.inr rfl⟩⟩

/-- The rank of the value selected by `r` among the `n + 1` values `x`: one plus the
number of values strictly below it. -/
noncomputable def Rule.rank {n : ℕ} (r : Rule (n + 1)) (x : Fin (n + 1) → ℝ) : ℕ :=
  1 + (Finset.univ.filter fun j => x j < x (r.time x)).card

/-- The expected rank of the value selected by `r`, the `n + 1` values being independent
and uniform on `[0, 1]`. -/
noncomputable def Rule.expectedRank {n : ℕ} (r : Rule (n + 1)) : ℝ :=
  ∫ x, (r.rank x : ℝ) ∂law (n + 1)

/-- `v n`: the least expected rank of the selected value over all stopping rules for `n`
values (Robbins' problem with full information). `v 0 = 0` by convention. -/
noncomputable def v : ℕ → ℝ
  | 0 => 0
  | n + 1 => ⨅ r : Rule (n + 1), r.expectedRank

/-- Base calibration: for `n = 1` observation, every stopping rule achieves expected rank `1`,
so `v 1 = 1`. -/
theorem v_one_eq_one : v 1 = 1 := sorry

/-- Certified rational lower bound on `V(5)` from the second-order relaxation table certificate
at `n = 5, m = 4`: `106240375709 / 2 ^ 36 <= v 5` (`~ 1.546000941147`). -/
theorem v5_lower_certified : (106240375709 : ℝ) / 2 ^ 36 ≤ v 5 := sorry

/-- Non-strict arithmetic lower bound `3 / 2 <= v 5`; strict separation of `V(5)` above `3 / 2`
follows from `v5_lower_certified` together with the exact rational comparison
`3 / 2 < 106240375709 / 2 ^ 36`. -/
theorem v5_lower_three_halves : (3 / 2 : ℝ) ≤ v 5 := sorry

/-- Monotonicity extension of the certified `n = 5` lower bound to every `n >= 5`. -/
theorem v_ge_five_lower (n : ℕ) (hn : 5 ≤ n) : (106240375709 : ℝ) / 2 ^ 36 ≤ v n := sorry

/-- Monotonicity extension of the `3 / 2` lower bound to every `n >= 5`. -/
theorem v_ge_five_three_halves (n : ℕ) (hn : 5 ≤ n) : (3 / 2 : ℝ) ≤ v n := sorry

end RobbinsV5
