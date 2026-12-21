module

public import TrueFourCycleHigherOffBirthAnchor
public import TrueFourCycleNaturalMeanDecomposition
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical
noncomputable section

/-- Four rooted colors indexed in physical rim order. Chord colors
are edges of the same root set but do not get a rim index. -/
def higherOffRimPair (i : Fin 4) : Finset (Fin 4) :=
  {i, i+1}

def higherOffCornersBlock (u : Fin 4) (A : Finset (Fin 4)) : Finset (Fin 4) :=
  Finset.univ.filter (fun i =>
    higherOffRimPair i=A ∨ ∃ z∈A, higherOffRimPair i={u,z})

/-- A non-root already has one seed-home edge (its initial pair).
An extra edge to a seed root can add only these colors, and when the
initial pair is a chord, any two rim colors in this block share u. -/
theorem higher_off_rooted_corner_block_adjacency (u v w : Fin 4) :
    (higherOffCornersBlock u {v,w}).card≤2 ∧
    ¬isOppositeRimPair (higherOffCornersBlock u {v,w}) := by
  fin_cases u <;> fin_cases v <;> fin_cases w <;> decide

/-- Two rim homes meeting at a seed corner cannot be opposite. -/
theorem higher_off_shared_seed_corner_adjacency (u i j : Fin 4)
    (hi : u∈higherOffRimPair i) (hj : u∈higherOffRimPair j) :
    ({i,j} : Finset (Fin 4)).card≤2 ∧
    ¬isOppositeRimPair ({i,j} : Finset (Fin 4)) := by
  fin_cases u <;> fin_cases i <;> fin_cases j <;>
    revert hi hj <;> decide

#print axioms higher_off_rooted_corner_block_adjacency
#print axioms higher_off_shared_seed_corner_adjacency
end
end JSP960.TrueFourCycle
