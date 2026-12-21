module

public import TrueFourCycleIndependentOffFreshFormalTerminalSlicing
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- The actual chosen terminal offer's three physical edges are
exactly the anchor-meeting rim and two spokes to its named third
label; no synthetic offers are added to the live roster. -/
theorem off_fresh_face_exact_from_real_tip (τ : Offer) (a v z : ℕ)
    (hRim : canonicalEdge a v∈τ.edges)
    (hTip : degreeGateThird (canonicalEdge a v) τ=z) :
    τ.edges.toFinset={canonicalEdge a v,canonicalEdge a z,canonicalEdge v z} := by
  have hKids := degree_gate_ordered_pair_children (a,v) τ hRim
  change τ.edges.toFinset.erase (canonicalEdge a v) =
    {canonicalEdge a (degreeGateThird (canonicalEdge a v) τ),
      canonicalEdge v (degreeGateThird (canonicalEdge a v) τ)} at hKids
  rw [hTip] at hKids
  calc
    _ = insert (canonicalEdge a v) (τ.edges.toFinset.erase (canonicalEdge a v)) :=
      (Finset.insert_erase (List.mem_toFinset.mpr hRim)).symm
    _ = _ := by rw [hKids]

/-- Removing the last raw top from the positive right arm gives the
actual reduced physical support list after cutting away the common
trunk. Names of formal slots never enter this list. -/
theorem off_fresh_joined_reduced_read_eq
    (paint : ℕ→ℕ) (L R P A B : List ℕ) (c k : ℕ)
    (hL : L=P++A) (hR : R=P++B++[c]) (hP : P.length=k) :
    (0::1::(P++A++B)).map paint =
      paint 0::paint 1::(L.map paint ++
        ((R.map paint).take ((R.map paint).length-1)).drop k) := by
  have hCut : ((R.map paint).take ((R.map paint).length-1)).drop k=B.map paint := by
    rw [hR,List.map_append,List.map_cons,List.map_nil]
    simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel,List.take_left]
    rw [List.map_append,←show (P.map paint).length=k by simpa using hP,List.drop_left]
  rw [hCut,hL]
  simp [List.map_append,List.append_assoc]

#print axioms off_fresh_face_exact_from_real_tip
#print axioms off_fresh_joined_reduced_read_eq
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
