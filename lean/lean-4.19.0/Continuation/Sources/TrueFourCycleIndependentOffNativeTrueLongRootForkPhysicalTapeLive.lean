module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkSharpActualReturn
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

private def offLongRootListLive {I : Type*} (A : I→I→Prop) :
    List I → I → I → Prop
  | [],x,y=>A x y
  | v::L,x,y=>A x v ∧ offLongRootListLive A L v y

theorem off_long_root_endpoint_list_live {I : Type*}
    (A : I→I→Prop) (j : ℕ) (t : Fin j→I) (x y : I) :
    offLongRootEndpointLive A j x y t ↔ offLongRootListLive A (List.ofFn t) x y := by
  induction j generalizing x with
  | zero => simp [offLongRootEndpointLive,offLongRootListLive]
  | succ j ih =>
    rw [List.ofFn_succ,offLongRootListLive,offLongRootEndpointLive,ih]

private theorem off_long_root_list_live_map {I : Type*}
    (G : Graph) (paint : I→ℕ) (L : List I) (x y : I) :
    offLongRootListLive (fun u v=>edge (paint u) (paint v)∈G.toFinset) L x y ↔
      offShortAliasRimPathEdges (paint x::(L.map paint++[paint y]))⊆G.toFinset := by
  induction L generalizing x with
  | nil => simp [offLongRootListLive,offShortAliasRimPathEdges]
  | cons z L ih =>
    rw [offLongRootListLive,ih]
    change (_ ∧ _) ↔
      insert (edge (paint x) (paint z))
        (offShortAliasRimPathEdges (paint z::(L.map paint++[paint y])))⊆G.toFinset
    exact Finset.insert_subset_iff.symm

def offLongRootSpokeName {G : Graph} {x : GraphVertex G}
    (u : effectivePhysicalSpoke G x) : ℕ :=
  offEndpoint x.val u.1.val

theorem off_long_root_spoke_name_injective
    (N : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N)) (x : GraphVertex G) :
    Function.Injective (offLongRootSpokeName (x:=x)) := by
  intro a b hab
  apply Subtype.ext
  apply Subtype.ext
  have ha := star_edge_offEndpoint x.val a.1.val
    (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp a.1.2))).1 a.2
  have hb := star_edge_offEndpoint x.val b.1.val
    (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp b.1.2))).1 b.2
  change offEndpoint x.val a.1.val=offEndpoint x.val b.1.val at hab
  exact ha.1.symm.trans (by rw [hab,hb.1])

def offLongRootEndpointHostBank (G : Graph) (x : GraphVertex G)
    (j : ℕ) (s : effectivePhysicalSpoke G x) : Finset (Fin j→effectivePhysicalSpoke G x) :=
  univ.filter (fun w : Fin j→effectivePhysicalSpoke G x => Function.Injective (Fin.cons (α := fun _ : Fin (j+1) => effectivePhysicalSpoke G x) s w) ∧
    offLongRootEndpointLive (fun u v=>edge (offLongRootSpokeName u) (offLongRootSpokeName v)∈G.toFinset) j s s w)

theorem off_long_root_endpoint_host_live_iff
    (G : Graph) (x : GraphVertex G) (j : ℕ) (s : effectivePhysicalSpoke G x)
    (w : Fin j→effectivePhysicalSpoke G x) :
    offLongRootEndpointLive (fun u v=>edge (offLongRootSpokeName u) (offLongRootSpokeName v)∈G.toFinset) j s s w ↔
      offShortAliasRimPathEdges (offLongRootSpokeName s::
          (List.ofFn (fun k=>offLongRootSpokeName (w k))++[offLongRootSpokeName s]))⊆G.toFinset := by
  rw [off_long_root_endpoint_list_live,off_long_root_list_live_map]
  simp only [List.map_ofFn,Function.comp_def]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
