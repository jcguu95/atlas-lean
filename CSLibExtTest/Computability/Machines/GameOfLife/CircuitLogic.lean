/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.GameOfLife.CircuitLogic

/-! # Trust audit for the original mega-cell Boolean next-state circuit -/

#print axioms Cslib.Computability.GameOfLife.CircuitLogic.nextCellRule_checked
#print axioms Cslib.Computability.GameOfLife.CircuitLogic.nextCell_eq_step
