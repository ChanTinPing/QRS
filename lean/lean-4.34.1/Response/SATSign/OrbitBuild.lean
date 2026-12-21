module

public import Response.SATSign.StencilSound
public import Response.SATSign.QuadratureGrid
public import Response.SATSign.CoeffRound
public import Response.SATSign.QuadratureCosts
public import Response.SATSign.Packed
@[expose] public section

namespace Response.SATSign

instance : Inhabited Box := ⟨⟨0,0⟩⟩

/-! Exact typed construction of the orbital quadrature. This executable
builder is separate from the semantic proof of its assembled enclosures. -/

def orbitH : ℕ := 1593
def orbitJ : ℕ := 72
def orbitB : ℕ := 108
def orbitC : ℕ := 448
def orbitP : ℕ := 56
def orbitK : ℕ := 128
def orbitV : ℤ := 2^orbitP
def coeffError : ℤ := (2*(orbitH+1)*(orbitH+24).choose 23 : ℕ)

structure OrbitGridRow where
  affine : Array ℤ
  errors : Array ℤ
  packed : ℤ
  shift : ℕ
  qWeight : Array ℤ
  deriving Repr, Inhabited

structure BuiltOrbitGrid where
  rows : Array OrbitGridRow
  intercept : Array Box
  offMesh : ℤ
  deriving Repr, Inhabited

structure NumericStencil where
  start : ℕ
  weight : Array ℤ
  remainder : ℤ
  base : ℕ
  deriving Repr, Inhabited

def stencilData (h : ℕ) : NumericStencil :=
  match orbitStencil h with
  | .inl i => ⟨i,#[],0,0⟩
  | .inr e =>
      ⟨e.start, ((List.finRange 7).filter (· ≠ e.place)).toArray.map e.weight, e.remainder,e.base⟩

def stencilTable : Array NumericStencil :=
  (List.range' 1 orbitH).toArray.map stencilData

def intFloorBits (z : ℤ) (bits : ℕ) : ℤ := z/(2^bits : ℤ)
def intCeilBits (z : ℤ) (bits : ℕ) : ℤ := ceilDiv z (2^bits : ℤ)

def absCeilSqrt (z : ℤ) : ℤ := (ceilSqrt z.toNat : ℤ)

/-- Walk past the single turning point of the squared coefficient ratio. -/
def stripSquare (j n : ℕ) : Nat → Nat → Int → Int
  | 0, _, p => p
  | fuel+1, h, p =>
    if j*j+16*n*n ≥ 64*((n+2)*h+1) then
      let r : ℤ := 8*(h:ℤ)-4*(n:ℤ)
      stripSquare j n fuel (h+1) (ceilDiv (p*(r*r+(j*j:ℕ))) (64*(h+1)^2))
    else p

def stripNodeBudget (j n : ℕ) : ℤ :=
  let p := stripSquare j n 2200 1 (ceilDiv (((j*j+16*n*n:ℕ):ℤ)*meshScale) 64)
  (normalizedWeightBox j n).hi * absCeilSqrt (p*meshScale)

def stripNodes : List (ℕ × ℕ) :=
  (List.range' 129 384).flatMap fun j => (List.range 33).map fun n => (j,n)

def stripRaw : ℤ := (stripNodes.map fun (j,n) => stripNodeBudget j n).sum

def stripBudget : ℤ := intCeilBits stripRaw (2*orbitC-orbitB)

def newOrbitRow (basis : Array NumericStencil) (j n : ℕ) : Except String OrbitGridRow := do
  let w := normalizedWeightBox j n
  let mut c := coeffGridStep n j 0 (meshScale,0)
  let mut a : Array ℤ := Array.replicate orbitJ 0
  let mut e : Array ℤ := Array.replicate (orbitJ+1) 0
  let mut q : Array ℤ := #[]
  for i in [0:orbitH] do
    let t := basis[i]!
    if t.weight.isEmpty then
      a := a.modify t.start (· + c.1*meshScale)
      if ((w.hi-w.lo)*|c.1|+w.hi*coeffError)*(i+1)*orbitScale ≥ meshScale^2 then
        throw s!"orbit quadrature weight roundoff: {(j,n,i)}"
      q := q.push (intFloorBits (c.1*w.lo*(i+1)) (2*orbitC-orbitB))
    else
      for k in [0:t.weight.size] do
        a := a.modify (t.start+k) (· + t.weight[k]!*c.1)
      e := e.modify t.base (· + (|c.1|+coeffError)*t.remainder)
    c := coeffGridStep n j (i+1) c
  e := e.set! orbitJ ((absCeilSqrt (c.1^2+c.2^2)+coeffError)*meshScale)
  a := a.map (fun z => intFloorBits z (2*orbitC-orbitB))
  e := e.map (fun z => intCeilBits z (2*orbitC-orbitB))
  let amax := a.foldl (fun r z => max r z.natAbs) 0
  let qmax := q.foldl (fun r z => max r z.natAbs) 0
  let shift := (if amax=0 then 0 else amax.log2+1)-orbitB
  if q.size ≠ orbitJ || shift > 55 || (qmax:ℤ)*2^shift ≥ orbitScale then
    throw s!"orbit row width: {(j,n)}"
  let word := pack ((2:ℤ)^orbitK) ((a.map (intFloorBits · (orbitB-orbitP+shift))).toList)
  return ⟨a,e,word,shift,q⟩

def harmonicGrid (n : ℕ) : ℤ := ((List.range n).map (fun (i : ℕ) => meshScale/((i:ℤ)+1))).sum

def interceptBox (h : ℕ) : Box :=
  let t := harmonicGrid (h-1)
  ⟨orbitScale/2-ceilDiv ((t+h)*orbitScale) (16*piMesh.lo),
   orbitScale/2-(t*orbitScale)/(16*piMesh.hi)⟩

def momentIntercept : Array Box := orderArray.map interceptBox

def buildOrbitGrid : Except String BuiltOrbitGrid := do
  let b := stencilTable
  let mut rows := #[]
  for (j,n) in meshNodes do
    rows := rows.push (← newOrbitRow b j n)
  let m := stripBudget
  if m*10^13 ≥ 6483*orbitScale || coeffError*orbitScale*orbitH*4096*8 ≥ meshScale then
    throw "orbit global strip or rounding budget"
  let base := momentIntercept
  if base.size ≠ orbitJ then
    throw "orbit intercept size"
  return ⟨rows,base,m+aliasCeiling⟩

end Response.SATSign
