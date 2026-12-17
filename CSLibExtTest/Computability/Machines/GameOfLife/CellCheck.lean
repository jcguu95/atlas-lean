/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.GameOfLife.CellCheck

/-!
# Kernel evaluation of a symbolic cell certificate

Three neighbours carry the same arbitrary stream variable and all other sites are dead.
The finite truth-table certificate proves that the next cell carries that variable.
This exercises finite assignment enumeration and the bridge to arbitrary environments.
-/

open Cslib.Computability.GameOfLife Cslib.Computability.GameOfLife.Symbolic

public section

namespace CslibTest.Computability.GameOfLife.CellCheck

def input : Fin 9 → Expr :=
  ![.const false, .var (0, 0), .var (0, 0), .var (0, 0), .const false,
    .const false, .const false, .const false, .const false]

theorem certificate : CellCertificate {(0, 0)} input (.var (0, 0)) := by
  refine ⟨by decide, by decide, ?_⟩
  decide

example (env : Environment) :
    env (0, 0) = localRule (fun i => (input i).eval env) := certificate.sound env

#print axioms certificate

end CslibTest.Computability.GameOfLife.CellCheck
