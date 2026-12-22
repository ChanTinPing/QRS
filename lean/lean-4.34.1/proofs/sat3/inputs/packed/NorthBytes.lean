module

public import Lean.Elab.Term
public meta import Lean.Elab.Term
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


end NorthBytes

