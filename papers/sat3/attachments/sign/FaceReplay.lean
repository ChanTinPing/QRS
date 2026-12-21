module

public import Response.SATSign.FaceIntegerKernel
@[expose] public section

open Response.SATSign

/- This is an independent execution of the integer box/score phase. It
accepts transient inputs from the reference matrix producer. Importing
this file adds no assumptions to a checked theorem. -/
namespace FaceReplay

def scalar : Int := 2^40
def boxScale : Int := 2^23
def matrixScale : Int := 2^41

def loadWord (b : ByteArray) (off : Nat) : Int64 := Id.run do
  let mut v : UInt64 := 0
  for k in [0:8] do
    v := v ||| ((b[off+k]!).toUInt64 <<< (8*k).toUInt64)
  return v.toInt64

def loadWords (b : ByteArray) (i n : Nat) : Array Int64 := Id.run do
  let mut a := Array.emptyWithCapacity n
  for j in [i:i+n] do
    a := a.push (loadWord b (8*j))
  return a

def iabs (x : Int64) : Int64 := if x<0 then -x else x

def inputSafe (n : Nat) (J : Array Int64) : Bool := Id.run do
  let z := matrixScale.toInt64
  for i in [0:n] do
    let mut s : Int64 := 0
    for j in [0:n] do
      let a := J[i*n+j]!
      if a≤ -z || z≤a || a != J[j*n+i]! then return false
      s := s+iabs a
    if z≤s then return false
  return true

def boundsSafe (l u : Array Int64) : Bool :=
  (l.zip u).all fun (a,b) => 0≤a && a≤b && b<2^21

def replies (n : Nat) (J l u : Array Int64) : Array (Int64 × Int64) := Id.run do
  let p := (l.zip u).map fun (a,b)=>a+b
  let r := (l.zip u).map fun (a,b)=>b-a
  let mut out := Array.emptyWithCapacity n
  for i in [0:n] do
    let mut a : Int64 := 0
    let mut d : Int64 := 0
    for j in [0:n] do
      let z := J[i*n+j]!
      a := a+z*p[j]!
      d := d+iabs z*r[j]!
    out := out.push (a,d)
  return out

def runFace (n : Nat) (J : Array Int64) (W ns : Array Int64)
    (b η : Int) (l u : Array Int64) : IO (Array Int64 × Array Int64 × Int) := do
  let mut lo := l
  let mut hi := u
  for k in [0:110] do
    unless boundsSafe lo hi do throw <| IO.userError s!"empty or out-of-range box at step {k}"
    let z := replies n J lo hi
    let mut lo' := lo
    let mut hi' := hi
    for i in [1:n] do
      let p := 2*η*(W[i]!).toInt
      let c := (ns[i]!).toInt
      let a := (z[i]!).1.toInt
      let d := (z[i]!).2.toInt
      lo' := lo'.set! i ((faceShrinkLo scalar b c p ((a-d)/2) (2^24) (2^57)
        (lo[i]!).toInt (u[i]!).toInt).toInt64)
      hi' := hi'.set! i ((faceShrinkHi scalar b c p ((a+d)/2) (2^24) (2^57)
        (hi[i]!).toInt).toInt64)
    lo := lo'
    hi := hi'
  unless boundsSafe lo hi do throw <| IO.userError "empty or out-of-range final box"
  let z := replies n J lo hi
  let mut total : Int := 0
  for i in [0:n] do
    let (a,d) := z[i]!
    total := total + gridScoreCell scalar matrixScale (2*boxScale) (2^56) b η (ns[i]!).toInt
      (W[i]!).toInt ((lo[i]!).toInt+(hi[i]!).toInt) ((hi[i]!).toInt-(lo[i]!).toInt) a.toInt d.toInt
  let E4 := scalar^4
  let score := ceilDiv ((total*(10^7*scalar)+E4*81*η)*10^12) (E4*(10^7*scalar))
  return (lo,hi,score)

def runFile (path : System.FilePath) : IO Unit := do
  let b ← IO.FS.readBinFile path
  let h := loadWords b 0 4
  let n := (h[0]!).toInt.toNat
  let count := (h[1]!).toInt.toNat
  unless n==2496 && 1≤count && count≤2 do
    throw <| IO.userError "invalid header"
  let B := 4+2*n+count
  unless b.size=8*(B+n*n+4*n*count) do
    throw <| IO.userError "invalid byte length"
  let W := loadWords b 4 n
  let ns := loadWords b (4+n) n
  let expected := loadWords b (4+2*n) count
  let J := loadWords b B (n*n)
  unless inputSafe n J do throw <| IO.userError "input matrix range/symmetry check failed"
  let rect := loadWords b (B+n*n) (4*n*count)
  let col (j k : Nat) : Array Int64 := (Array.range n).map fun i=>rect[j*n*count+i*count+k]!
  for k in [0:count] do
    let (lo,hi,score) ← runFace n J W ns (h[2]!).toInt (h[3]!).toInt (col 0 k) (col 1 k)
    unless lo==col 2 k && hi==col 3 k && score==(expected[k]!).toInt do
      throw <| IO.userError s!"box or final score differs, column {k}: {score}"
    IO.println s!"{path}, column {k}: 110 sweeps, exact final endpoints, upper {score} (scale 1e12)"

end FaceReplay

def main (xs : List String) : IO Unit := do
  if xs.isEmpty then throw <| IO.userError "provide one or more exported face fixture files"
  for x in xs do FaceReplay.runFile x
