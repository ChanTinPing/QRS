module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartSupport
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPlanOfFn
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_paid_plan_support_eq {N s : ℕ} (P : ℕ→Option (ℕ×Bool))
    (f : DegreeGatePlanLabels N s) :
    degreeAuxPhysicalMotif (degreeGateSlotTemplate (degreeGateSymbolicParents P s)) f =
      insert (canonicalEdge (degreeAuxFill f 0) (degreeAuxFill f 1))
        (degreeGateRealTraceEdges (degreeGateHostPlanReplay (degreeGatePairMap (degreeAuxFill f) (0,1))
          P ((List.range' 2 s).map (degreeAuxFill f)))) := by
  let F := degreeGateSymbolicTrace P s
  let C := degreeAuxFill f
  have hLen : F.length=s := by simp [F,degreeGateSymbolicTrace]
  have heq := degree_gate_host_plan_replay_relabel C (0,1) P (List.range' 2 s)
  change _ = F.map (degreeGatePlanRelabel C) at heq
  rw [heq]
  ext e
  constructor
  · rintro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_insert_self _ _
    · obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp hx
      have hi : i.val<F.length := hLen.symm ▸ i.isLt
      let a := F[i.val]
      have hEq₁ : a.1=degreeGateSymbolicParents P s i := rfl
      have hEq₂ : a.2=i.val+2 := degree_gate_symbolic_birth_label P s i
      apply mem_insert_of_mem
      apply mem_biUnion.mpr
      refine ⟨degreeGatePlanRelabel C a,List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨a,List.getElem_mem hi,rfl⟩),?_⟩
      cases b <;> simp [degreeGatePlanRelabel,degreeGatePairMap,degreeGateSlotArc,hEq₁,hEq₂,C]
  · intro h
    rcases mem_insert.mp h with rfl|h
    · exact mem_image_of_mem _ (mem_insert_self _ _)
    · obtain ⟨a,ha,hM⟩ := mem_biUnion.mp h
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      obtain ⟨i,hi,hiB⟩ := List.mem_iff_getElem.mp hb
      let j : Fin s := ⟨i,hLen ▸ hi⟩
      have h1 : b.1=degreeGateSymbolicParents P s j := (congrArg Prod.fst hiB).symm
      have h2 : b.2=j.val+2 := (congrArg Prod.snd hiB).symm.trans (degree_gate_symbolic_birth_label P s j)
      rcases mem_insert.mp hM with eEq|eEq
      · subst e
        apply mem_image.mpr
        refine ⟨degreeGateSlotArc (degreeGateSymbolicParents P s) (j,true),
          mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)),?_⟩
        simp [degreeGateSlotArc,degreeGatePlanRelabel,degreeGatePairMap,h1,h2,j,C]
      · have eEq := mem_singleton.mp eEq
        subst e
        apply mem_image.mpr
        refine ⟨degreeGateSlotArc (degreeGateSymbolicParents P s) (j,false),
          mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)),?_⟩
        simp [degreeGateSlotArc,degreeGatePlanRelabel,degreeGatePairMap,h1,h2,j,C]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
