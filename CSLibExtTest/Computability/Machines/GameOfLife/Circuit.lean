/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.GameOfLife.Circuit

/-!
# Checks for concrete Game of Life circuit interfaces

The examples check the original nine-cell spaceship and an empty active-port phase. The
axiom reports cover matched closed interfaces and their reduction to ordinary evolution.
-/

open Cslib.Computability.GameOfLife

example : (lwssLocal .east).card = 9 := by
  decide

example : activePorts ∅ 29 = ∅ := by
  simp [activePorts, phasePorts]

#print axioms Cslib.Computability.GameOfLife.circuitModifiers_canClear
#print axioms Cslib.Computability.GameOfLife.CircuitRun.closed
