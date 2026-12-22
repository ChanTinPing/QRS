module

/- Reproducibility tool, not a theorem relied on by the library.  Run
  lake env lean papers/sat3/attachments/sign/OrbitReplay.lean
and compare with verify_integer_orbit.py. The two output boxes are tested
independently: reachability from δ₁/₂ and closure of the narrower box. -/
public import Response.SATSign.OrbitUpdate
public meta import Response.SATSign.OrbitUpdate
@[expose] public section
open Response.SATSign
def orbitReplay : IO Unit := do
  let beginTime ← IO.monoMsNow
  let g ← IO.ofExcept buildOrbitGrid
  let gridTime ← IO.monoMsNow
  IO.println s!"{g.rows.size} rows / {g.offMesh}"
  let X := (orbitLimits.map Prod.snd).toArray
  let mut a := (orbitInit.map Prod.snd).toArray
  for i in [0:105] do
    a ← IO.ofExcept (advanceOrbit g a)
    if i%10=0 || i=104 then
      IO.println s!"step {i+1}: m1 = {a[0]!.lo*10^10/orbitScale}, {ceilDiv (a[0]!.hi*10^10) orbitScale}; contained {(X.zipWith boxInside a).count true}/72"
  let b ← IO.ofExcept (advanceOrbit g X)
  let n := (X.zipWith boxInside a).count true
  let m := (X.zipWith boxInside b).count true
  if n≠72 || m≠72 then throw (IO.userError s!"not closed: {n},{m}")
  IO.println s!"selected entrance {n}, invariant {m}"

  let endTime ← IO.monoMsNow
  IO.println s!"grid {gridTime-beginTime} ms; replay {endTime-gridTime} ms"
  
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
#eval orbitReplay
