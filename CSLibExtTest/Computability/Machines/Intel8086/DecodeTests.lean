/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Machines.Intel8086.Decode

/-! # Tests for the 8086 decoder -/

open Cslib.Machines.Intel8086

example : decode [0x87, 0xcf] = some (.xchgReg .cx .di, 2) := by decide

example : decode [0x8b, 0x06, 0x34, 0x12] =
    some (.mov (.reg .ax) (.memory ⟨none, none, 0x1234, .ds⟩), 4) := by decide

example : decode [0x8d, 0xc0] = none := by decide

example : decode [0x39, 0xd7] = some (.alu .cmp (.reg .di) (.reg .dx), 2) := by decide

example : decode [0x72, 0xc5] = some (.branch .below 0xffc5, 2) := by decide

example : decode [0xf3, 0xa4] = some (.repMovsb, 2) := by decide

example : decode [0x50] = some (.push (.reg .ax), 1) := by decide

example : decode [0x5f] = some (.pop .di, 1) := by decide

example : decode [0x3c, 0] = some (.aluByte .cmp .al (.immediate 0), 2) := by decide

example : decodeRM 256 [] = none := by decide
