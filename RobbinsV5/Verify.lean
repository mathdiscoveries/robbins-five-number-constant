/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RobbinsV5

/-!
# Axiom Verification Gate (`RobbinsV5.Verify`)

Generated and checked by AI systems.

Queries the exact kernel axioms of the 35 explicitly listed theorems imported
through the root module `RobbinsV5` (5 Palomar-compared theorems, 8
specification-bridge and base calibration theorems, and 22 pure-kernel
`n = 5, m = 4` certificate theorems under `RobbinsV5.Cert.N5`).
`RobbinsV5/Sanity.lean` exposes 16 additional public theorems under the same
namespace that are checked separately, and public definitions or
compiler-generated auxiliary theorems are not separately queried here.
Every theorem must depend only on the standard Lean 4 axioms
`{propext, Classical.choice, Quot.sound}` (zero `sorry`, zero `Lean.ofReduceBool`,
zero `Lean.trustCompiler`).
-/

#print axioms RobbinsV5.Cert.N5.C0001
#print axioms RobbinsV5.Cert.N5.C0002
#print axioms RobbinsV5.Cert.N5.C0003
#print axioms RobbinsV5.Cert.N5.C0004
#print axioms RobbinsV5.Cert.N5.S0001_00
#print axioms RobbinsV5.Cert.N5.S0001_01
#print axioms RobbinsV5.Cert.N5.S0001_02
#print axioms RobbinsV5.Cert.N5.S0001_03
#print axioms RobbinsV5.Cert.N5.S0002_00
#print axioms RobbinsV5.Cert.N5.S0002_01
#print axioms RobbinsV5.Cert.N5.S0002_02
#print axioms RobbinsV5.Cert.N5.S0002_03
#print axioms RobbinsV5.Cert.N5.S0003_00
#print axioms RobbinsV5.Cert.N5.S0003_01
#print axioms RobbinsV5.Cert.N5.S0004_00
#print axioms RobbinsV5.Cert.N5.S0004_01
#print axioms RobbinsV5.Cert.N5.S0005
#print axioms RobbinsV5.Cert.N5.chain
#print axioms RobbinsV5.Cert.N5.grid_ok
#print axioms RobbinsV5.Cert.N5.le_v
#print axioms RobbinsV5.Cert.N5.relaxed
#print axioms RobbinsV5.Cert.N5.value
#print axioms RobbinsV5.history_eq
#print axioms RobbinsV5.law_eq
#print axioms RobbinsV5.rule_expectedRank_eq
#print axioms RobbinsV5.rule_one_expectedRank
#print axioms RobbinsV5.rule_one_rank
#print axioms RobbinsV5.rule_rank_eq
#print axioms RobbinsV5.rule_time_eq
#print axioms RobbinsV5.v5_lower_certified
#print axioms RobbinsV5.v5_lower_three_halves
#print axioms RobbinsV5.v_eq_robbins_v
#print axioms RobbinsV5.v_ge_five_lower
#print axioms RobbinsV5.v_ge_five_three_halves
#print axioms RobbinsV5.v_one_eq_one
