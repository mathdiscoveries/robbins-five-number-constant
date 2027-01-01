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
public import Robbins.Cert.Spec
public import Robbins.Cert.SO.EvalK

/-!
# The decoded tables of a second-order run

A claimed table is a list of literals of up to 16 packed states (Robbins/Cert/SO/EvalK.lean). Its states
in rank order are `decAll d T`; the state of a sorted tuple `k` is the one of rank `rank k` (the rank
of section 2 of the format), and `uhOf`, `sgOf` read its fields. `TableOK g d t T`: the table has one
state per sorted tuple of local indices of `G_t`, and the decoded state of index `idx` is the field
`idx % 16` of the literal `idx / 16` (what the lookups of the evaluator read).
-/

@[expose] public section

namespace Robbins.Cert.SO.K

open Robbins.Cert Robbins.Cert.K

/-- The rank of a sorted tuple (section 2 of the format): `sum over l of C (k_l + l, l + 1)`. -/
def rank {m : ℕ} (k : Fin m → ℕ) : ℕ := ∑ l : Fin m, (k l + (l : ℕ)).choose ((l : ℕ) + 1)

/-- `W = 48 (d + 2)`, the bits of a state with `d + 1` slopes. -/
def Wd (d : ℕ) : ℕ := 48 * (d + 2)

/-- The states of a table, in rank order. -/
noncomputable def decAll (d : ℕ) (T : List ℕ) : List ℕ := lfoldr (decLit (Wd d) (2 ^ Wd d - 1)) [] T

/-- The packed state of `k`. -/
noncomputable def stOf (d : ℕ) (T : List ℕ) (k : Fin (d + 1) → ℕ) : ℕ := (decAll d T).getD (rank k) 0

/-- `uh (k)` of a table. -/
noncomputable def uhOf (d : ℕ) (T : List ℕ) (k : Fin (d + 1) → ℕ) : ℕ := stOf d T k % 2 ^ 48

/-- `sg (k)_l` of a table. -/
noncomputable def sgOf (d : ℕ) (T : List ℕ) (k : Fin (d + 1) → ℕ) (l : Fin (d + 1)) : ℕ :=
  stOf d T k / 2 ^ (48 * ((l : ℕ) + 1)) % 2 ^ 48

/-- A table of time `t`: one state per sorted tuple of local indices of `G_t`, and the decoded
state of index `idx` is the field `idx % 16` of the literal `idx / 16` (what the lookups of the
evaluator read). -/
def TableOK (g : Grid) (d t : ℕ) (T : List ℕ) : Prop :=
  (decAll d T).length = (g.cnt t + d + 1).choose (d + 1) ∧
    ∀ idx, idx < (decAll d T).length →
      (decAll d T).getD idx 0 = T.getD (idx / 16) 0 / 2 ^ (Wd d * (idx % 16)) % 2 ^ Wd d


/-- The tables of the times `t, t + 1, ..., n`, every step checked. -/
def ChainSO (g : Grid) : ℕ → List (List ℕ) → Prop
  | _, [] => False
  | t, [x] => t = g.n ∧ checkLast g x = true
  | t, x :: y :: rest => checkStep g t y x = true ∧ ChainSO g (t + 1) (y :: rest)

end Robbins.Cert.SO.K
