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

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Range
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.BinaryRec
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.L1
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Cases
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Measurability
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Robbins' problem: the frozen definitions

Values `x 0, x 1, ..., x n` (that is `n + 1` values, `x t` being the value `X_{t+1}` of the
textbook) are drawn independently and uniformly on `[0, 1]` and shown one at a time. After seeing
`x t` the decision maker either stops and selects `x t`, or rejects it for good and goes on; at the
last time `n` it must select `x n`. The rule may use every value seen so far (full information).
The loss is the rank of the selected value among all `n + 1` values: one plus the number of values
strictly below it. `v (n + 1)` is the least expected rank over all stopping rules; `v 0 = 0` is a
convention (there is no value to select).

Model.
* The law of the values (`law`) is the product of `n` copies of Lebesgue measure restricted to
  `[0, 1]`: the uniform distribution on the unit cube. It is a probability measure
  (`isProbabilityMeasure_law`).
* A stopping rule (`Rule`) gives, for each time `t`, a measurable set `stopSet t` of histories
  `x 0, ..., x t` (`history x t : Fin (t + 1) → ℝ`) on which it stops. The selected time
  (`Rule.time`) is the first time `t` whose history lies in `stopSet t`, and the last time if there
  is none; so the set given for the last time plays no role. Every stopping time adapted to the
  values has this form (take for `stopSet t` a Borel set whose preimage is the event of stopping at
  `t`), so the rules here are exactly the deterministic stopping rules. Randomized rules do not
  lower the infimum and are not part of this statement.
* Ties have probability `0`; the rank counts the values strictly below the selected one.
* `v (n + 1) = ⨅ r, r.expectedRank` is an infimum in `ℝ`. The set of rules is nonempty (the
  instance below) and the expected ranks are at least `1`, so this is the true infimum and not a
  junk value; `Robbins/Basic` proves the bounds.

The targets are stated in `Robbins/Target.lean`.
-/

@[expose] public section

namespace Robbins

open MeasureTheory

/-- The uniform distribution on `[0, 1]`, Lebesgue measure restricted to `[0, 1]`, is a probability
measure. -/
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
instance (n : ℕ) : Nonempty (Rule n) :=
  ⟨⟨fun _ => ∅, fun _ => MeasurableSet.empty⟩⟩

open Classical in
/-- The time selected by the rule `r` on the values `x`: the first time `t` whose history is in the
stop set of `t`, and the last time `n` if there is none. -/
noncomputable def Rule.time {n : ℕ} (r : Rule (n + 1)) (x : Fin (n + 1) → ℝ) : Fin (n + 1) :=
  (Finset.univ.filter fun t => history x t ∈ r.stopSet t ∨ t = Fin.last n).min'
    ⟨Fin.last n, by simp⟩

/-- The rank of the value selected by `r` among the `n + 1` values `x`: one plus the number of
values strictly below it. -/
noncomputable def Rule.rank {n : ℕ} (r : Rule (n + 1)) (x : Fin (n + 1) → ℝ) : ℕ :=
  1 + (Finset.univ.filter fun j => x j < x (r.time x)).card

/-- The expected rank of the value selected by `r`, the `n + 1` values being independent and
uniform on `[0, 1]`. -/
noncomputable def Rule.expectedRank {n : ℕ} (r : Rule (n + 1)) : ℝ :=
  ∫ x, (r.rank x : ℝ) ∂law (n + 1)

/-- `v n`: the least expected rank of the selected value over all stopping rules for `n` values
(Robbins' problem with full information). `v 0 = 0` by convention. -/
noncomputable def v : ℕ → ℝ
  | 0 => 0
  | n + 1 => ⨅ r : Rule (n + 1), r.expectedRank

end Robbins
