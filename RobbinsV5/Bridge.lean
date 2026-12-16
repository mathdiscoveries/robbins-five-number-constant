/-
Copyright (c) 2026 mt0-svg (mt0-svg/robbins-problem, Apache-2.0).
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

Notice of modifications: Written by Tyler B. Hughes to bridge the
self-contained `RobbinsV5` specification (`RobbinsV5/Defs.lean`, shared
verbatim with `Challenge.lean`) to `Robbins.v` from `mt0-svg/robbins-problem`
(Apache 2.0, commit `01b5ac243000d1ba4a772628383f1d1ec03839b1`) and prove all
5 Palomar-compared theorems from the kernel-checked `n = 5, m = 4`
certificate (`RobbinsV5.Cert.N5.Final`) and `Robbins.v_monotone`
(`Robbins.Mono.TheoremC`).
-/
module

public import RobbinsV5.Defs
public import RobbinsV5.Cert.N5.Final
public import Robbins.Statement
public import Mathlib.Logic.Equiv.Defs
import Robbins.Mono.TheoremC
import Mathlib.Tactic.NormNum

@[expose] public section

namespace RobbinsV5

open MeasureTheory

/-- Canonical bijection between `RobbinsV5.Rule n` and `Robbins.Rule n`. -/
def ruleEquiv (n : ℕ) : Rule n ≃ Robbins.Rule n where
  toFun r := ⟨r.stopSet, r.measurableSet_stopSet⟩
  invFun r := ⟨r.stopSet, r.measurableSet_stopSet⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem law_eq (n : ℕ) : law n = Robbins.law n := rfl

theorem history_eq {n : ℕ} (x : Fin n → ℝ) (t : Fin n) :
    history x t = Robbins.history x t := rfl

theorem rule_time_eq {n : ℕ} (r : Rule (n + 1)) (x : Fin (n + 1) → ℝ) :
    r.time x = (ruleEquiv (n + 1) r).time x := by
  unfold Rule.time Robbins.Rule.time
  congr 1

theorem rule_rank_eq {n : ℕ} (r : Rule (n + 1)) (x : Fin (n + 1) → ℝ) :
    r.rank x = (ruleEquiv (n + 1) r).rank x := by
  unfold Rule.rank Robbins.Rule.rank
  rw [rule_time_eq]

theorem rule_expectedRank_eq {n : ℕ} (r : Rule (n + 1)) :
    r.expectedRank = (ruleEquiv (n + 1) r).expectedRank := by
  unfold Rule.expectedRank Robbins.Rule.expectedRank
  simp_rw [rule_rank_eq, law_eq]

/-- Exact equality between the self-contained `RobbinsV5.v` and `Robbins.v`. -/
theorem v_eq_robbins_v : ∀ n : ℕ, v n = Robbins.v n
  | 0 => rfl
  | n + 1 => by
    unfold v Robbins.v iInf
    apply congrArg sInf
    ext y
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨ruleEquiv (n + 1) r, (rule_expectedRank_eq r).symm⟩
    · rintro ⟨r, rfl⟩
      refine ⟨(ruleEquiv (n + 1)).symm r, ?_⟩
      simpa using rule_expectedRank_eq ((ruleEquiv (n + 1)).symm r)

theorem rule_one_rank (r : Rule 1) (x : Fin 1 → ℝ) : r.rank x = 1 := by
  unfold Rule.rank
  have hfilt : (Finset.univ.filter fun j : Fin 1 => x j < x (r.time x)) = ∅ := by
    ext j
    have hj : j = r.time x := Subsingleton.elim j (r.time x)
    simp [hj]
  rw [hfilt]
  simp

theorem rule_one_expectedRank (r : Rule 1) : r.expectedRank = 1 := by
  unfold Rule.expectedRank
  simp_rw [rule_one_rank]
  norm_cast
  rw [integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Base calibration: for `n = 1` observation, every stopping rule achieves expected rank `1`,
so `v 1 = 1`. -/
theorem v_one_eq_one : v 1 = 1 := by
  unfold v
  simp_rw [rule_one_expectedRank]
  exact ciInf_const

/-- Certified rational lower bound on `V(5)` from the second-order relaxation table certificate
at `n = 5, m = 4`: `106240375709 / 2 ^ 36 <= v 5` (`~ 1.546000941147`). -/
theorem v5_lower_certified : (106240375709 : ℝ) / 2 ^ 36 ≤ v 5 := by
  rw [v_eq_robbins_v]
  have h := RobbinsV5.Cert.N5.le_v
  refine le_trans ?_ h
  norm_num [Robbins.Cert.SO.K.DS]

/-- Non-strict arithmetic lower bound `3 / 2 <= v 5`; strict separation of `V(5)` above `3 / 2`
follows from `v5_lower_certified` together with the exact rational comparison
`3 / 2 < 106240375709 / 2 ^ 36`. -/
theorem v5_lower_three_halves : (3 / 2 : ℝ) ≤ v 5 := by
  refine le_trans ?_ v5_lower_certified
  norm_num

/-- Monotonicity extension of the certified `n = 5` lower bound to every `n >= 5`. -/
theorem v_ge_five_lower (n : ℕ) (hn : 5 ≤ n) : (106240375709 : ℝ) / 2 ^ 36 ≤ v n := by
  refine le_trans v5_lower_certified ?_
  rw [v_eq_robbins_v, v_eq_robbins_v]
  exact Robbins.v_monotone hn

/-- Monotonicity extension of the `3 / 2` lower bound to every `n >= 5`. -/
theorem v_ge_five_three_halves (n : ℕ) (hn : 5 ≤ n) : (3 / 2 : ℝ) ≤ v n := by
  refine le_trans ?_ (v_ge_five_lower n hn)
  norm_num

end RobbinsV5
