# Sum-free endpoint verification on Lean 4.37.1

`lake build Response.SumFree` compiled the 19 project modules in the sum-free closure using Lean 4.37.1 (compiler commit `6be762c4573d467cf3159beda61a8e74cc269a36`) and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The [build and axiom output](lake-audit.log) and [source and object hashes](SOURCES-AND-OBJECTS.tsv) describe that run. Historical records for earlier toolchains are unchanged.

From `lean/lean-4.34.1`, with the pinned Mathlib cache prepared, run:

```sh
lake build Response.SumFree
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Response.SumFree
#check (Response.SumFree.bennett : Response.SumFree.Bennett)
#print axioms Response.SumFree.bennett
LEAN
```

The declaration depends on `propext`, `Classical.choice` and `Quot.sound` only.
