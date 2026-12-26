module

public import Lean.Elab.Term
public meta import Lean.Elab.Term

/-!
Each certificate elaborates to an exact natural-number expression. Each
word is a big-endian string, and the first word is the least significant.
The compact form stores either a word or its 64-bit complement, whichever
fits in 63 bits. A length letter A–L (a–l for complements) precedes zero
to eleven digits in the URL-safe base-64 alphabet. No IO or evaluation
axiom is involved. Large inputs use bounded numerals, additions and shifts
so the exporter and verifier can process their decimal encodings efficiently.
The kernel checks the subsequent arithmetic proofs.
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

/-- Keep each exported decimal numeral small. Each block has 128 little-endian
64-bit words, except possibly the last. Pairing adjacent blocks doubles their
width until a join would need a shift above 65536 bits. Remaining blocks are
combined from high to low at that fixed width. -/
private def chunkExpr (words : Array Nat) : Expr := Id.run do
  let chunkWords := 128
  if words.size ≤ chunkWords then return mkRawNatLit (join words)
  let mut terms : Array Expr := #[]
  for chunk in [:(words.size + chunkWords - 1) / chunkWords] do
    let lo := chunk * chunkWords
    terms := terms.push (mkRawNatLit (join (words.extract lo (lo + chunkWords))))
  let mut bits := 64 * chunkWords
  while terms.size > 1 && bits ≤ 32768 do
    let mut next : Array Expr := #[]
    for i in [0:terms.size:2] do
      let lo := terms[i]!
      if let some hi := terms[i+1]? then
        let up := mkApp2 (mkConst ``Nat.shiftLeft) hi (mkRawNatLit bits)
        next := next.push (mkApp2 (mkConst ``Nat.add) lo up)
      else
        next := next.push lo
    terms := next
    bits := 2 * bits
  let mut acc := terms.back!
  for j in [1:terms.size] do
    let up := mkApp2 (mkConst ``Nat.shiftLeft) acc (mkRawNatLit bits)
    acc := mkApp2 (mkConst ``Nat.add) terms[terms.size - 1 - j]! up
  return acc

elab "packed64" x:str : term => do
  let some words := compactWords x.getString
    | throwError "invalid compact certificate literal"
  return chunkExpr words


/-- Proposed binomial products for a fixed row of the ray kernel.
Only used as data. The ordinary coefficient formula checks every pair
before any of these values can contribute to an inequality. -/
private def kernelCoeff (d s r : Nat) : Expr := Id.run do
  let mut coeff := if d = 2 then (s+1)*(s+2)/2 else 1
  let mut total := 0
  let mut packet := 0
  for k in [:min s r + 1] do
    total := total + coeff
    packet := packet + (coeff <<< (640*k))
    coeff := coeff * (s-k) * (r-k) / ((k+1)*(k+d+1))
  let mut digits := #[]
  while packet != 0 do
    digits := digits.push (packet &&& 18446744073709551615)
    packet := packet >>> 64
  return mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Nat) (mkConst ``Nat)
    (chunkExpr digits) (mkRawNatLit total)

private partial def coeffTree (d s lo hi : Nat) : Expr :=
  if lo+1 ≥ hi then kernelCoeff d s lo
  else
    let mid := (lo+hi)/2
    let ty := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Nat) (mkConst ``Nat)
    let b := mkApp2 (mkConst ``Nat.ble) (mkRawNatLit mid) (mkBVar 0)
    mkApp4 (mkConst ``cond [.one]) ty b (coeffTree d s mid hi) (coeffTree d s lo mid)

elab "north_coeff_row " d:num s:num : term => do
  unless d.getNat = 0 || d.getNat = 2 do throwError "expected offset 0 or 2"
  let hi := if d.getNat = 0 then 26 else s.getNat+1
  return mkLambda `r .default (mkConst ``Nat) (coeffTree d.getNat s.getNat 0 hi)

end NorthBytes
