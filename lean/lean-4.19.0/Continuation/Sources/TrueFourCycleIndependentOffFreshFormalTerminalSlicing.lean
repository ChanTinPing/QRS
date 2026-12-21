module

public import TrueFourCycleIndependentOffFreshActualSharedTrunkRead
public import TrueFourCycleIndependentOffFreshActualJoinedAtlas
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Upon orienting the nonempty outward arm with its retained
formal anchor first, the last formal new top is exactly the
meeting copy to be dropped. The earlier read stays untouched. -/
theorem off_fresh_actual_top_read_snoc
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (e : Edge) (he : e∈S.graph)
    (hne : e≠(0,1)) :
    ∃ P : List ℕ, P.length+1=(degreeGateResourceAddress S hs e he).length ∧
      (degreeGateAncestralBirths S hs e he).map Offer.c=P++[e.2] := by
  let t := degreeGateBirthOf hs e he hne
  have ht := degree_gate_birth_of_spec hs e he hne
  let p := degreeGateBirthParent t
  have hp := degree_gate_tree_parent_decreases S e t ht.1 ht.2
  let P := degreeGateAncestralBirths S hs p hp.1
  refine ⟨P.map Offer.c,?_,?_⟩
  · rw [List.length_map,degree_gate_resource_address_step S hs e he hne,List.length_append,List.length_singleton]
    exact congrArg (fun l : ℕ=>l+1) (off_fresh_actual_ancestor_length_eq_word S hs p hp.1)
  · rw [degreeGateAncestralBirths,dif_neg hne]
    change (P++[t]).map Offer.c=P.map Offer.c++[e.2]
    rw [List.map_append,List.map_cons,List.map_nil,degree_gate_child_top t e ht.2]

/-- Right-arm positivity lets the exact two chronological formal
lists share their certified first k births and delete only the
second meeting copy at the end of the right list. -/
theorem off_fresh_actual_formal_lists_trunk_and_terminal
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (e f : Edge) (he : e∈S.graph) (hf : f∈S.graph)
    (k : ℕ) (hNonRoot : f≠(0,1))
    (hkLeft : k≤(degreeGateResourceAddress S hs e he).length)
    (hkRight : k<(degreeGateResourceAddress S hs f hf).length)
    (hShared : ∀ i<k,DegreeGateSharedIndex (degreeGateResourceAddress S hs e he)
      (degreeGateResourceAddress S hs f hf) i) :
    ∃ P A B : List ℕ,
      (degreeGateAncestralBirths S hs e he).map Offer.c=P++A ∧
      (degreeGateAncestralBirths S hs f hf).map Offer.c=P++B++[f.2] ∧ P.length=k := by
  let L := degreeGateAncestralBirths S hs e he
  let R := degreeGateAncestralBirths S hs f hf
  have hTake := off_fresh_actual_ancestor_take_of_shared S hs e f he hf k
    hShared hkLeft hkRight.le
  obtain ⟨Z,hZ,hR⟩ := off_fresh_actual_top_read_snoc S hs f hf hNonRoot
  have hkZ : k≤Z.length := by omega
  have hP : (L.take k).map Offer.c = Z.take k := by
    change L.take k=R.take k at hTake
    rw [hTake,List.map_take,hR]
    rw [List.take_append_eq_append_take,Nat.sub_eq_zero_of_le hkZ,List.take_zero,List.append_nil]
  refine ⟨Z.take k,(L.drop k).map Offer.c,Z.drop k,?_,?_,?_⟩
  · rw [←hP,←List.map_append,List.take_append_drop]
  · change R.map Offer.c=_
    rw [hR,List.take_append_drop]
  · simp [List.length_take,Nat.min_eq_left hkZ]

#print axioms off_fresh_actual_top_read_snoc
#print axioms off_fresh_actual_formal_lists_trunk_and_terminal
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
