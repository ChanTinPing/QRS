module

public import Response.SATSign.OrbitBuild
public import Response.SATSign.OrbitFastExp
@[expose] public section

namespace Response.SATSign

structure OrbitUpdateInput where
  mid : Array ℤ
  halfwidth : Array ℤ
  extendedUpper : Array ℤ
  absRounding : ℤ
  modeCap : ℤ
  inverseCap : ℤ
  deriving Repr, Inhabited

structure OrbitTangent where
  lo : ℤ
  hi : ℤ
  expLo : ℤ
  deriving Repr, Inhabited

def orbitDot (a b : Array ℤ) : ℤ := (a.zipWith (·*·) b).foldl (·+·) 0

def orbitReadLo : Array ℕ := (List.range' 1 orbitH).toArray.map firstGreaterEq
def orbitReadHi : Array ℕ := (List.range' 1 orbitH).toArray.map (fun i => firstGreaterEq (i+1)-1)

def orbitDensityLo : ℤ := 3*alphaNumerators.lo
def orbitDensityHi : ℤ := 3*alphaNumerators.hi

def checkedExp (x : ℤ) : Except String Box :=
  if |x|≤32*orbitScale then .ok (expEnclosureFast x)
  else .error s!"exponent outside [-32,32]: {x}"

def orbitInputs (s : Array Box) : Except String OrbitUpdateInput := do
  if s.size ≠ orbitJ then throw "bad orbit box size"
  let c := orbitReadLo.map (fun i => (s[i]!).lo)
  let u := orbitReadHi.map (fun i => (s[i]!).hi)
  let tail := ceilDiv ((s.back!).hi*(4*orbitScale-c.foldl (·+·) 0)) 2
  if tail < 0 then throw "negative orbit tail"
  let r := orbitDensityHi
  let F := orbitScale
  let H := alphaScale
  let ex := (← checkedExp (ceilDiv (r*((u.extract 1 u.size).foldl (fun a p => a+p^2) 0+tail)) (2*H*F))).hi
  let inv := F+ex-(← checkedExp (-ceilDiv (r*(u[0]!)^2) (2*H*F))).lo
  if max ex inv ≥ 5*F then throw "inverse-moment budget failed"
  let v := 4*(c[0]!)^2-6*(u[1]!)^2+4*(c[2]!)^2-(u[3]!)^2
  let cap := (← checkedExp (ceilDiv (max (-orbitDensityLo*v) (-r*v)) (H*F))).hi
  let lower := s.map (fun p => orbitDensityLo*p.lo^2/(H*F))
  let upper := s.map (fun p => ceilDiv (r*p.hi^2) (H*F))
  let mid := lower.zipWith (fun l h => (l+h)/2) upper
  let width := upper.zipWith (·-·) mid
  return ⟨mid,width,upper.push (ceilDiv (r*tail) (H*F)),2*upper.foldl (·+·) 0,cap,inv⟩

def orbitTangentOn (cent rad l h : ℤ) : Except String OrbitTangent := do
  let F := orbitScale
  if l>h then throw "empty clipped exponential box"
  let t := (l+h)/2
  let e := ← checkedExp t
  let slopeDefect := fun z : ℤ => do
    let y := F+z-t
    return (← checkedExp z).hi*F-y*(if 0≤y then e.lo else e.hi)
  let res := max 0 (max (← slopeDefect l) (← slopeDefect h))
  let c := e.lo*(cent+F*(F-t))
  let s := e.lo*rad+27*(e.hi-e.lo)*F^2
  return ⟨c-s,c+s+res*F,e.lo⟩

def orbitTangent (x : OrbitUpdateInput) (r : OrbitGridRow) : Except String OrbitTangent := do
  let F := orbitScale
  let cent := orbitDot r.affine x.mid
  let rad := orbitDot r.errors x.extendedUpper + x.absRounding
  let d := rad + orbitDot (r.affine.map abs) x.halfwidth
  let l := max (-26*F) ((cent-d)/F)
  let h := min 0 (ceilDiv (cent+d) F)
  orbitTangentOn cent rad l h

def rowSigns (G : BuiltOrbitGrid) (x : OrbitUpdateInput) (ts : Array OrbitTangent)
    (k : ℕ) : Except String Box := do
  let mut total : ℤ := 0
  let mut minus : ℤ := 0
  let mut plus : ℤ := 0
  for i in [0:G.rows.size] do
    let r := G.rows[i]!
    let y := ts[i]!
    let w := r.qWeight[k]!
    minus := minus + w*(if w<0 then y.hi else y.lo)
    plus := plus + w*(if w<0 then y.lo else y.hi)
    total := total + intFloorBits (w*y.expLo) (2*orbitB-orbitP-r.shift)*r.packed
  let mut adj : ℤ := 0
  let radix : ℤ := 2^(orbitK-1)
  for w in x.halfwidth do
    let a := digit radix total
    total := rest radix total
    adj := adj + |a| *w
  if total ≠ 0 then throw "packed coefficient overflow"
  adj := ceilDiv (adj+2*G.rows.size*orbitV*x.halfwidth.foldl (·+·) 0) (orbitV^2)
  let h := orderArray[k]!
  let F := orbitScale
  let extra := adj+2*G.rows.size+G.offMesh*h+
    ceilDiv (x.modeCap*absCeilSqrt (ceilDiv (h*F^2) (2*33*2^32))) F
  let p := G.intercept[k]!
  let l := max 0 (p.lo+intFloorBits minus (3*orbitB)-extra)
  let u := min F (p.hi+ceilDiv plus (F^3)+extra)
  if l>u then throw s!"empty updated coordinate: {h}"
  return ⟨l,u⟩

def advanceOrbit (G : BuiltOrbitGrid) (s : Array Box) : Except String (Array Box) := do
  let X := ← orbitInputs s
  let ts ← G.rows.mapM (orbitTangent X)
  let mut a := #[]
  for i in [0:orbitJ] do
    a := a.push (← rowSigns G X ts i)
  return a

def orbitBoxes (n : ℕ) (G : BuiltOrbitGrid) : Except String (Array Box) := do
  let mut s := (orbitInit.map Prod.snd).toArray
  for _ in [0:n] do
    s := ← advanceOrbit G s
  return s

def boxInside (a b : Box) : Bool := a.lo≤b.lo && b.hi≤a.hi

def orbitChecker : Except String (Array Box × Array Box) := do
  let G := ← buildOrbitGrid
  let X := (orbitLimits.map Prod.snd).toArray
  let a := ← orbitBoxes 105 G
  let b := ← advanceOrbit G X
  if !(X.zipWith boxInside a).all id || !(X.zipWith boxInside b).all id then
    throw "orbit enclosure or its invariant did not pass"
  return (a,b)

end Response.SATSign
