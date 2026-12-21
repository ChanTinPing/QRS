module

public import TrueFourCycleIndependentOffFreshActualOutwardBirthDisjoint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Exhaustion-side anchor theorem: a shared formal terminal anchor
is forced to survive from the actual fork entrance along every
child of both native branches. Different child spokes at the last
common birth preserve a common fork height. -/
theorem off_fresh_actual_common_anchor_from_terminal
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (hS : OffFreshUniqueBirthTops S)
    (e f : Edge) (he : e∈S.graph) (hf : f∈S.graph) (k a : ℕ)
    (hkE : k≤(degreeGateResourceAddress S hs e he).length)
    (hkF : k≤(degreeGateResourceAddress S hs f hf).length)
    (hCut : ∀ i, DegreeGateSharedIndex (degreeGateResourceAddress S hs e he)
      (degreeGateResourceAddress S hs f hf) i ↔ i<k)
    (hA : offFreshIncidentFormal a e) (hB : offFreshIncidentFormal a f) :
    let L := offFreshActualFormalSteps S hs e he
    let R := offFreshActualFormalSteps S hs f hf
    (offFreshIncidentFormal a (offFreshFormalEnd (0,1) (L.take k)) ∧
      ∀ q∈L.drop k,offFreshIncidentFormal a q.2) ∧
    (offFreshIncidentFormal a (offFreshFormalEnd (0,1) (R.take k)) ∧
      ∀ q∈R.drop k,offFreshIncidentFormal a q.2) := by
  intro L R
  let e0 := offFreshFormalEnd (0,1) (L.take k)
  let f0 := offFreshFormalEnd (0,1) (R.take k)
  obtain ⟨hLM,hLE,hLP⟩ := off_fresh_actual_formal_steps_spec S hs e he
  obtain ⟨hRM,hRE,hRP⟩ := off_fresh_actual_formal_steps_spec S hs f hf
  change L.map Prod.fst=_ at hLM
  change R.map Prod.fst=_ at hRM
  change offFreshFormalEnd (0,1) L=e at hLE
  change offFreshFormalEnd (0,1) R=f at hRE
  have hLt := (off_fresh_formal_birth_path_append (0,1) (L.take k) (L.drop k)).mp
    (by simpa only [List.take_append_drop] using hLP)
  have hRt := (off_fresh_formal_birth_path_append (0,1) (R.take k) (R.drop k)).mp
    (by simpa only [List.take_append_drop] using hRP)
  have hT := off_fresh_actual_ancestor_take_of_shared S hs e f he hf k
    (fun i hi=>(hCut i).mpr hi) hkE hkF
  have hPre : (L.take k).map Prod.fst=(R.take k).map Prod.fst := by
    rw [List.map_take,List.map_take,hLM,hRM,hT]
  have hTop : (L.take k).map (fun q=>q.1.c)=(R.take k).map (fun q=>q.1.c) := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map Offer.c) hPre
  have hLevel : e0.2=f0.2 := by
    change (offFreshFormalEnd (0,1) (L.take k)).2=(offFreshFormalEnd (0,1) (R.take k)).2
    rw [off_fresh_actual_formal_end_height _ _ hLt.1,
      off_fresh_actual_formal_end_height _ _ hRt.1,hTop]
  have he0 : e0∈S.graph := off_fresh_formal_end_in_graph S (0,1) hs.root_mem _
    (fun q hq=>(off_fresh_actual_formal_steps_live S hs e he q (List.mem_of_mem_take hq)).2)
  have hf0 : f0∈S.graph := off_fresh_formal_end_in_graph S (0,1) hs.root_mem _
    (fun q hq=>(off_fresh_actual_formal_steps_live S hs f hf q (List.mem_of_mem_take hq)).2)
  have heE : offFreshFormalEnd e0 (L.drop k)=e := by
    change offFreshFormalEnd (offFreshFormalEnd (0,1) (L.take k)) (L.drop k)=e
    rw [←off_fresh_formal_end_append,List.take_append_drop]
    exact hLE
  have hfF : offFreshFormalEnd f0 (R.drop k)=f := by
    change offFreshFormalEnd (offFreshFormalEnd (0,1) (R.take k)) (R.drop k)=f
    rw [←off_fresh_formal_end_append,List.take_append_drop]
    exact hRE
  have hDis : ((L.drop k).map Prod.fst).Disjoint ((R.drop k).map Prod.fst) := by
    rw [List.map_drop,List.map_drop,hLM,hRM]
    exact off_fresh_actual_outward_birth_lists_disjoint S hs e f he hf k hCut
  exact off_fresh_shared_terminal_anchor_existed_at_fork S hS a (L.drop k) (R.drop k) e0 f0
    he0 hf0 hLevel hLt.2 hRt.2
    (fun q hq=>(off_fresh_actual_formal_steps_live S hs e he q (List.mem_of_mem_drop hq)).1)
    (fun q hq=>(off_fresh_actual_formal_steps_live S hs f hf q (List.mem_of_mem_drop hq)).1)
    hDis (heE.symm ▸ hA) (hfF.symm ▸ hB)

#print axioms off_fresh_actual_common_anchor_from_terminal
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
