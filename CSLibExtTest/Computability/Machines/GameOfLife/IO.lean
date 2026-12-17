/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.GameOfLife.IOComposition
import CSLibExt.Computability.Machines.GameOfLife.IOPorts

/-!
# Checks for Game of Life input/output semantics

The executable example checks that a cleared empty interface performs the ordinary empty
Game of Life update. The axiom reports cover I/O elimination, arbitrary-family composition,
and matched-port internalization.
-/

open Cslib.Computability.GameOfLife

example : ioStep (Modifier.mk ∅ ∅ ∅ ∅ ∅).clear ∅ ∅ := by
  rw [ioStep_clear_iff]
  simp

#print axioms Cslib.Computability.GameOfLife.ioSteps_clear_eq_iterate
#print axioms Cslib.Computability.GameOfLife.ioStep_iUnion
#print axioms Cslib.Computability.GameOfLife.Run.iUnion
#print axioms Cslib.Computability.GameOfLife.Run.assertPort
