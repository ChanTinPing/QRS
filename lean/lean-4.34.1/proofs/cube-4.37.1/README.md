# Hypercube verification on Lean 4.37.1

`lake build Response.Cube.UniformStep Response.Cube` compiled the original released-source endpoint and facade, a closure of 136 local modules. The run used Lean 4.37.1 (compiler commit `6be762c4573d467cf3159beda61a8e74cc269a36`) and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The [build and axiom output](lake-audit.log) and [source and object hashes](SOURCES-AND-OBJECTS.tsv) describe that run. The Johnson–Pinto statement and proof source `Response/Cube/UniformStep.lean` are unchanged.

From `lean/lean-4.34.1`, with the pinned Mathlib cache prepared:

```sh
lake build Response.Cube.UniformStep Response.Cube
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Response.Cube
#check (Response.Cube.Sequential.johnson_pinto_steps : Response.Cube.Sequential.JohnsonPintoSteps)
#print axioms Response.Cube.Sequential.johnson_pinto_steps
#print axioms Response.Cube.Sequential.free_iff_no_cycle
#print axioms Response.Cube.Sequential.legal_iff_no_cycle
LEAN
```

All three declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.
