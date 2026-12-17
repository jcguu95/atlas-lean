/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.GameOfLife.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# The original mega-cell's Boolean next-state circuit

The expression follows `nextCell` in the HOL construction, including its pairwise
XOR and carry terms. Exhaustive kernel checking of the nine Boolean inputs proves
that the circuit computes B3/S23. The semantic theorem applies at every site of an
arbitrary infinite configuration.

## References

* [Myreen and Carneiro, *Verified compilation into Conway's Game of Life*
  (`gol_in_gol_circuit2Script.sml`,
  `nextCell_def`)][myreenCarneiro2025GolFormalization]
-/

@[expose] public section

namespace Cslib.Computability.GameOfLife.CircuitLogic

/-- Boolean circuit expressions referring to cells at integer displacements. -/
inductive CellExpr where
  | cell (offset : Point)
  | neg (arg : CellExpr)
  | conj (left right : CellExpr)
  | disj (left right : CellExpr)
  | xor (left right : CellExpr)
  deriving DecidableEq

/-- Evaluate a Boolean circuit expression against an arbitrary cell assignment. -/
def CellExpr.eval (env : Point → Bool) : CellExpr → Bool
  | .cell p => env p
  | .neg x => !(x.eval env)
  | .conj x y => x.eval env && y.eval env
  | .disj x y => x.eval env || y.eval env
  | .xor x y => Bool.xor (x.eval env) (y.eval env)

/-- The exact Boolean expression computed by the original mega-cell circuit. -/
def nextCell : CellExpr :=
  let e1 := CellExpr.xor (.cell ![0, 1]) (.cell ![-1, 1])
  let e2 := CellExpr.xor (.cell ![1, 0]) (.cell ![1, 1])
  let e3 := CellExpr.xor (.cell ![0, -1]) (.cell ![1, -1])
  let e4 := CellExpr.xor (.cell ![-1, 0]) (.cell ![-1, -1])
  let e5 := CellExpr.conj (.cell ![0, 1]) (.cell ![-1, 1])
  let e6 := CellExpr.conj (.cell ![0, -1]) (.cell ![1, -1])
  let e7 := CellExpr.conj (.cell ![-1, 0]) (.cell ![-1, -1])
  let e8 := CellExpr.conj (.cell ![1, 0]) (.cell ![1, 1])
  let e9 := CellExpr.xor e2 (.xor e3 e4)
  let e10 := CellExpr.disj (.conj e2 (.xor e3 e4)) e8
  let e11 := CellExpr.disj (.conj e1 e9) e5
  let e12 := CellExpr.disj (.conj e3 e4) e6
  let e13 := CellExpr.xor e10 (.xor e12 e7)
  .conj (.disj (.cell ![0, 0]) (.xor e1 e9))
    (.conj (.xor e11 e13) (.neg (.disj (.conj e11 e13)
      (.disj (.conj e10 (.xor e12 e7)) (.conj e12 e7)))))

/-- The same circuit evaluated on the standard nine-entry Moore input vector. -/
def nextCellRule (v : Fin 9 → Bool) : Bool :=
  let e1 := Bool.xor (v 7) (v 6)
  let e2 := Bool.xor (v 5) (v 8)
  let e3 := Bool.xor (v 2) (v 3)
  let e4 := Bool.xor (v 4) (v 1)
  let e5 := v 7 && v 6
  let e6 := v 2 && v 3
  let e7 := v 4 && v 1
  let e8 := v 5 && v 8
  let e9 := Bool.xor e2 (Bool.xor e3 e4)
  let e10 := (e2 && Bool.xor e3 e4) || e8
  let e11 := (e1 && e9) || e5
  let e12 := (e3 && e4) || e6
  let e13 := Bool.xor e10 (Bool.xor e12 e7)
  (v 0 || Bool.xor e1 e9) && (Bool.xor e11 e13 &&
    !((e11 && e13) || ((e10 && Bool.xor e12 e7) || (e12 && e7))))

/-- The spatial circuit expression and indexed Boolean implementation agree. -/
theorem nextCell_eval (env : Point → Bool) :
    nextCell.eval env = nextCellRule (fun i => env (mooreOffsets i)) := by
  have h0 : (![0, 0] : Point) = 0 := by decide
  simp only [nextCell, CellExpr.eval, h0, nextCellRule]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
-- Exhaustively reducing all 512 Boolean neighbourhoods needs more elaborator fuel.
/-- Every one of the 512 Moore-neighbourhood assignments is kernel checked. -/
theorem nextCellRule_checked : ∀ v : Fin 9 → Bool, nextCellRule v = localRule v := by
  decide

/-- The original mega-cell Boolean expression computes the Game of Life local rule. -/
theorem nextCell_eval_eq_localRule (env : Point → Bool) :
    nextCell.eval env = localRule (fun i => env (mooreOffsets i)) := by
  rw [nextCell_eval, nextCellRule_checked]

/-- The original circuit computes one simultaneous update on the entire integer plane. -/
theorem nextCell_eq_step (env : Point → Bool) :
    alive (fun p => nextCell.eval (fun q => env (p + q))) = step (alive env) := by
  ext p
  simp [nextCell_eval_eq_localRule, localRule, liveNeighbors_alive]

end Cslib.Computability.GameOfLife.CircuitLogic
