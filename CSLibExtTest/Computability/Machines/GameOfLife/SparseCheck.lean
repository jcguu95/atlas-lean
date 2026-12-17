/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.GameOfLife.SparseCheck

/-!
# Checks for sparse symbolic Game of Life transitions

The empty finite state passes the executable checker, and the soundness theorem lifts that
finite result to equality of infinite-plane configurations for every stream environment.
-/

open Cslib.Computability.GameOfLife Cslib.Computability.GameOfLife.Symbolic

example : Sparse.empty.checkStep Sparse.empty = true := by
  decide

example (env : Environment) :
    step (Sparse.empty.lookup.state env) = Sparse.empty.lookup.state env :=
  Sparse.step_of_checkStep (by decide) env

#print axioms Cslib.Computability.GameOfLife.Symbolic.Sparse.step_of_checkStep
