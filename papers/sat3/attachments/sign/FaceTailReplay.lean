module

public import Response.SATSign.FaceTailInteger
@[expose] public section

open Response.SATSign

def main (xs : List String) : IO Unit := do
  let [path] := xs | throw <| IO.userError "provide the reference arm and upper moment fixture"
  let raw ← IO.FS.readFile path
  let xs ← ((raw.replace "\r\n" "\n").splitOn "\n").filter (fun s=>!s.isEmpty) |>.mapM fun x : String =>
    match x.toInt? with
    | some a=>pure a
    | none=>throw <| IO.userError s!"invalid integer: {x}"
  let t := xs.toArray
  unless t.size=62*2+1594 do throw <| IO.userError "invalid fixture size"
  let arms := (Array.range 62).map fun i=>(t[2*i]!,t[2*i+1]!)
  let hi := (Array.range 1594).map fun i=>t[62*2+i]!
  unless arms.all (fun (x,w)=>0<x && x≤tailGridMass && 0<w) &&
    arms.foldl (fun a b=>a+b.2) 0==tailGridMass do
    throw <| IO.userError "invalid atomic law"
  unless hi.all (fun x=>0≤x && x≤tailGridScalar) do
    throw <| IO.userError "invalid upper moments"
  let H := gridTailCharges arms hi
  IO.println s!"tail upper numerators (1e-12): {H.first}, {H.second}"
  unless H.hasTests && H.first==1924557 && H.second==3458659 do
    throw <| IO.userError "tail replay failed"
