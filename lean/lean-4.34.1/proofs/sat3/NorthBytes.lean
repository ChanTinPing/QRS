module

public import Lean.Elab.Term
public meta import Lean.Elab.Term

/-!
The certificate literals elaborate to ordinary natural number literals. Each
word is a big-endian string, and the first word is the least significant.
The compact form stores either a word or its 64-bit complement, whichever
fits in 63 bits. A length letter A–L (a–l for complements) precedes zero
to eleven digits in the URL-safe base-64 alphabet. No IO or evaluation
axiom is involved. The kernel checks the subsequent arithmetic proofs.
-/
public meta section
open Lean
namespace NorthBytes
def unpack (s : String) : Array Nat := Id.run do
  let mut v := 0
  let mut i := 0
  let mut a := #[]
  for c in s.toUTF8 do
    let d := c.toNat
    let n := if d ≤ 57 then d - 48 else d - 87
    v := v * 16 + n
    i := i + 1
    if i == 16 then
      a := a.push v
      v := 0
      i := 0
  return a

def join (a : Array Nat) : Nat := Id.run do
  let mut b := a
  let mut shift := 64
  while 1 < b.size do
    let mut c := #[]
    for i in [0:b.size:2] do
      c := c.push (b[i]! + (b[i+1]?.getD 0 <<< shift))
    shift := 2*shift
    b := c
  return b[0]?.getD 0

def isHex (s : String) : Bool := s.toUTF8.size % 16 == 0 &&
    s.toUTF8.data.all (fun c => (48 ≤ c && c ≤ 57) || (97 ≤ c && c ≤ 102))

elab "raw64" x:str : term => do
  let s := x.getString
  unless isHex s do throwError "expected a multiple of 16 hex digits"
  return mkRawNatLit (join (unpack s))

private def digit (b : Nat) : Nat :=
  if 65 ≤ b && b ≤ 90 then b - 65
  else if 97 ≤ b && b ≤ 122 then b - 97 + 26
  else if 48 ≤ b && b ≤ 57 then b - 48 + 52
  else if b == 45 then 62
  else if b == 95 then 63
  else 64

def compactWords (s : String) : Option (Array Nat) := do
  let data := s.toUTF8
  guard (0 < data.size)
  let mut words := #[]
  let mut i := 0
  while i < data.size do
    let tag := data[i]!.toNat
    let flip := 97 ≤ tag
    let base := if flip then 97 else 65
    guard (base ≤ tag && tag ≤ base + 11)
    let len := tag - base
    i := i + 1
    guard (i + len ≤ data.size)
    let mut v := 0
    for j in [0:len] do
      let d := digit data[i + j]!.toNat
      guard (d < 64 && (j != 0 || d != 0))
      v := v * 64 + d
    guard (v < 9223372036854775808)
    words := words.push (if flip then 18446744073709551615 - v else v)
    i := i + len
  return words

elab "packed64" x:str : term => do
  let some words := compactWords x.getString
    | throwError "invalid compact certificate literal"
  return mkRawNatLit (join words)

end NorthBytes

