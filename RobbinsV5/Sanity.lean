/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RobbinsV5
import Mathlib.Tactic.NormNum

/-!
# Statement-Fidelity Sanity & Hypothesis-Satisfiability Witnesses (`RobbinsV5.Sanity`)

Generated and checked by AI systems.

Provides:
1. Canonical kernel-matched hypothesis-satisfiability witnesses for all binder-bearing
   compared theorems in `Challenge.lean` (`v_ge_five_lower`, `v_ge_five_three_halves`).
2. Affirmative and negative calibration tests for every specification definition in
   `Challenge.lean` / `RobbinsV5.Defs` (`law`, `history`, `Rule`, `Rule.time`,
   `Rule.rank`, `Rule.expectedRank`, `v`).
-/

@[expose] public section

namespace RobbinsV5

open MeasureTheory

def rStop0 : Rule 2 :=
  ⟨fun _ => Set.univ, fun _ => MeasurableSet.univ⟩

def rNever : Rule 2 :=
  ⟨fun _ => ∅, fun _ => MeasurableSet.empty⟩

def rOne : Rule 1 :=
  ⟨fun _ => ∅, fun _ => MeasurableSet.empty⟩

-- 1. Canonical hypothesis-satisfiability witnesses for binder-bearing compared theorems

theorem v_ge_five_lower_nonvacuous : ∃ (n : ℕ) (_ : 5 ≤ n), True :=
  ⟨5, le_rfl, trivial⟩

theorem v_ge_five_three_halves_nonvacuous : ∃ (n : ℕ) (_ : 5 ≤ n), True :=
  ⟨5, le_rfl, trivial⟩

-- 2. Affirmative and negative definition calibration tests

theorem sanity_law_pos : law 1 Set.univ = 1 :=
  MeasureTheory.measure_univ

theorem sanity_law_neg : law 1 ∅ ≠ 1 := by
  simp

theorem sanity_history_pos :
    history (fun j : Fin 2 => (j.1 : ℝ)) 0 0 = 0 := by
  simp [history]

theorem sanity_history_neg :
    history (fun j : Fin 2 => (j.1 : ℝ)) 0 0 ≠ 1 := by
  simp [history]

theorem sanity_rule_pos :
    (Rule.mk (fun (_ : Fin 2) => Set.univ) (fun _ => MeasurableSet.univ)).stopSet 0 = Set.univ :=
  rfl

theorem sanity_rule_neg : (rStop0 : Rule 2) ≠ (rNever : Rule 2) := by
  intro h
  have h0 := congrArg (fun r => r.stopSet 0) h
  simp [rStop0, rNever] at h0

theorem sanity_rule_time_pos :
    Rule.time rStop0 (fun j : Fin 2 => (j.1 : ℝ)) = 0 := by
  unfold Rule.time
  apply le_antisymm
  · exact Finset.min'_le _ 0 (by simp [rStop0])
  · exact Fin.zero_le _

theorem sanity_rule_time_neg :
    Rule.time rStop0 (fun j : Fin 2 => (j.1 : ℝ)) ≠ 1 := by
  rw [sanity_rule_time_pos]
  decide

theorem sanity_rule_rank_pos :
    Rule.rank rStop0 (fun j : Fin 2 => (j.1 : ℝ)) = 1 := by
  unfold Rule.rank
  rw [sanity_rule_time_pos]
  have hfilt :
      (Finset.univ.filter fun j : Fin 2 => (j.1 : ℝ) < ((0 : Fin 2).1 : ℝ)) = ∅ := by
    ext j
    simp
  rw [hfilt]
  simp

theorem sanity_rule_rank_neg :
    Rule.rank rStop0 (fun j : Fin 2 => (j.1 : ℝ)) ≠ 2 := by
  rw [sanity_rule_rank_pos]
  decide

theorem sanity_rule_expectedRank_pos : Rule.expectedRank rOne = 1 :=
  rule_one_expectedRank rOne

theorem sanity_rule_expectedRank_neg : Rule.expectedRank rOne ≠ 2 := by
  rw [sanity_rule_expectedRank_pos]
  norm_num

theorem sanity_v_pos : v 0 = 0 ∧ v 1 = 1 :=
  ⟨rfl, v_one_eq_one⟩

theorem sanity_v_neg : v 1 ≠ 0 := by
  rw [v_one_eq_one]
  norm_num

end RobbinsV5
