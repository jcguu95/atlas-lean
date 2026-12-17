/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.Intel8086.State

/-!
# 8086 instruction decoding

This module describes the register, operand and instruction syntax needed by a verified
Sector Lisp execution trace, together with a pure decoder for those encodings. It covers
the word and byte register forms, sixteen-bit ModR/M addressing, relative control transfers,
stack operations and REP MOVSB used by that trace. Unsupported opcodes decode to `none`.

No instruction execution, interrupt delivery, device behavior or fixed program image is
included. Original formalization by jcguu95.
-/
@[expose] public section

namespace Cslib.Machines.Intel8086

/-- Encoding order of the eight 8086 byte-register fields. -/
inductive ByteReg where
  | al | cl | dl | bl | ah | ch | dh | bh
  deriving DecidableEq, Repr

/-- Decode the low three bits of a register field as a byte register. -/
def byteRegOfCode (code : Nat) : ByteReg :=
  match code % 8 with
  | 0 => .al | 1 => .cl | 2 => .dl | 3 => .bl
  | 4 => .ah | 5 => .ch | 6 => .dh | _ => .bh

/-- The byte arithmetic operations represented by this decoder. -/
inductive ByteAluOperation where
  | add | sub | cmp
  deriving DecidableEq, Repr

/-- Decode the low three bits of a register field as a word register. -/
def regOfCode (code : Nat) : Reg :=
  match code % 8 with
  | 0 => .ax | 1 => .cx | 2 => .dx | 3 => .bx
  | 4 => .sp | 5 => .bp | 6 => .si | _ => .di

/-- A sixteen-bit ModR/M effective address with its default segment. -/
structure EffectiveAddress where
  base : Option Reg
  index : Option Reg
  displacement : Word
  segment : Segment
  deriving DecidableEq, Repr

/-- A word operand is either a word register or a segmented effective address. -/
inductive Operand where
  | reg (r : Reg)
  | memory (ea : EffectiveAddress)
  deriving DecidableEq, Repr

/-- The word arithmetic operations represented by this decoder. -/
inductive AluOperation where
  | add | sub | cmp
  deriving DecidableEq, Repr

/-- The short-branch conditions represented by this decoder. -/
inductive Condition where
  | below | belowOrEqual | above | equal | notEqual | sign | notSign
  deriving DecidableEq, Repr

/-- A byte ALU source is either a byte register or an immediate byte. -/
inductive ByteOperand where
  | reg (r : ByteReg)
  | immediate (value : Byte)
  deriving DecidableEq, Repr

/-- The instruction forms represented by this decoder. -/
inductive Instruction where
  | xchgReg (a b : Reg)
  | mov (destination source : Operand)
  | lea (destination : Reg) (ea : EffectiveAddress)
  | push (source : Operand)
  | pop (destination : Reg)
  | callRelative (displacement : Word)
  | ret
  | repMovsb
  | aluByte (operation : ByteAluOperation) (destination : ByteReg) (source : ByteOperand)
  | alu (operation : AluOperation) (destination source : Operand)
  | branch (condition : Condition) (displacement : Word)
  deriving DecidableEq, Repr

/-- Decode a sixteen-bit r/m addressing field. BP forms default to SS and all
other indirect forms default to DS; `direct` selects the displacement-only form. -/
def eaOfCode (code : Nat) (displacement : Word) (direct : Bool) : EffectiveAddress :=
  if direct then ⟨none, none, displacement, .ds⟩ else
  match code % 8 with
  | 0 => ⟨some .bx, some .si, displacement, .ds⟩
  | 1 => ⟨some .bx, some .di, displacement, .ds⟩
  | 2 => ⟨some .bp, some .si, displacement, .ss⟩
  | 3 => ⟨some .bp, some .di, displacement, .ss⟩
  | 4 => ⟨some .si, none, displacement, .ds⟩
  | 5 => ⟨some .di, none, displacement, .ds⟩
  | 6 => ⟨some .bp, none, displacement, .ss⟩
  | _ => ⟨some .bx, none, displacement, .ds⟩

/-- Sign-extend the low byte of `b` into a sixteen-bit displacement. -/
def signedByte (b : Nat) : Word :=
  BitVec.ofNat 16 (if b < 128 then b else b + 65280)

/-- Decode a ModR/M byte and its displacement. The returned count is the number
of displacement bytes consumed after the ModR/M byte. -/
def decodeRM (modrm : Nat) (tail : List Nat) : Option (Operand × Nat) :=
  if modrm ≥ 256 then none else
  match modrm / 64 with
  | 0 => if modrm % 8 = 6 then
      match tail with
      | lo :: hi :: _ =>
        some (.memory (eaOfCode 6 (BitVec.ofNat 16 (lo + 256 * hi)) true), 2)
      | _ => none
    else some (.memory (eaOfCode modrm 0 false), 0)
  | 1 => match tail with
      | b :: _ => some (.memory (eaOfCode modrm (signedByte b) false), 1)
      | _ => none
  | 2 => match tail with
      | lo :: hi :: _ =>
        some (.memory (eaOfCode modrm (BitVec.ofNat 16 (lo + 256 * hi)) false), 2)
      | _ => none
  | _ => some (.reg (regOfCode modrm), 0)

/-- Decode a two-operand word arithmetic instruction and report its total length. -/
def decodeWordAlu (operation : AluOperation) (direction : Bool)
    (modrm : Nat) (tail : List Nat) : Option (Instruction × Nat) := do
  let (rm, extra) ← decodeRM modrm tail
  let reg := Operand.reg (regOfCode (modrm / 8))
  pure (.alu operation (if direction then reg else rm) (if direction then rm else reg),
    2 + extra)

/-- Decode the represented short-branch opcode as its flag condition. -/
def conditionOfOpcode : Nat → Option Condition
  | 0x72 => some .below
  | 0x76 => some .belowOrEqual
  | 0x77 => some .above
  | 0x74 => some .equal
  | 0x75 => some .notEqual
  | 0x78 => some .sign
  | 0x79 => some .notSign
  | _ => none

/-- Decode one supported instruction and return it with its byte length.
Unsupported, truncated and malformed encodings return `none`. -/
def decode (bytes : List Nat) : Option (Instruction × Nat) :=
  match bytes with
  | 0x87 :: m :: _ => if m < 256 ∧ m / 64 = 3 then
      some (.xchgReg (regOfCode (m / 8)) (regOfCode m), 2) else none
  | 0x89 :: m :: tail => do
      let (destination, extra) ← decodeRM m tail
      pure (.mov destination (.reg (regOfCode (m / 8))), 2 + extra)
  | 0x8b :: m :: tail => do
      let (source, extra) ← decodeRM m tail
      pure (.mov (.reg (regOfCode (m / 8))) source, 2 + extra)
  | 0x8d :: m :: tail => do
      let (source, extra) ← decodeRM m tail
      match source with
      | .memory ea => pure (.lea (regOfCode (m / 8)) ea, 2 + extra)
      | .reg _ => none
  | 0x39 :: m :: tail => decodeWordAlu .cmp false m tail
  | 0x3b :: m :: tail => decodeWordAlu .cmp true m tail
  | 0x29 :: m :: tail => decodeWordAlu .sub false m tail
  | 0x2b :: m :: tail => decodeWordAlu .sub true m tail
  | 0x01 :: m :: tail => decodeWordAlu .add false m tail
  | 0x03 :: m :: tail => decodeWordAlu .add true m tail
  | 0xff :: m :: tail => if m / 8 % 8 = 6 then do
      let (source, extra) ← decodeRM m tail
      pure (.push source, 2 + extra)
      else none
  | 0xe8 :: lo :: hi :: _ =>
      some (.callRelative (BitVec.ofNat 16 (lo + 256 * hi)), 3)
  | 0xc3 :: _ => some (.ret, 1)
  | 0xf3 :: 0xa4 :: _ => some (.repMovsb, 2)
  | 0x00 :: m :: _ => if m < 256 ∧ m / 64 = 3 then
      some (.aluByte .add (byteRegOfCode m) (.reg (byteRegOfCode (m / 8))), 2)
      else none
  | 0x3c :: value :: _ =>
      some (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 value)), 2)
  | op :: displacement :: _ => if (conditionOfOpcode op).isSome then do
      let condition ← conditionOfOpcode op
      pure (.branch condition (signedByte displacement), 2)
      else if 0x90 ≤ op ∧ op ≤ 0x97 then some (.xchgReg .ax (regOfCode op), 1)
      else if 0x50 ≤ op ∧ op ≤ 0x57 then some (.push (.reg (regOfCode op)), 1)
      else if 0x58 ≤ op ∧ op ≤ 0x5f then some (.pop (regOfCode op), 1)
      else none
  | op :: _ => if 0x90 ≤ op ∧ op ≤ 0x97 then some (.xchgReg .ax (regOfCode op), 1)
      else if 0x50 ≤ op ∧ op ≤ 0x57 then some (.push (.reg (regOfCode op)), 1)
      else if 0x58 ≤ op ∧ op ≤ 0x5f then some (.pop (regOfCode op), 1)
      else none
  | [] => none

end Cslib.Machines.Intel8086
