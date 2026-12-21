module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPlanShape
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open Filter
open scoped Classical
noncomputable section

theorem degree_gate_symbolic_paid_embed {N s : ℕ} (P : ℕ→Option (ℕ×Bool))
    (f : Fin (s+2)→Fin N) (x : Edge) (G : Graph)
    (hRoot : canonicalEdge (degreeAuxFill f 0) (degreeAuxFill f 1)∈G)
    (hChord : canonicalEdge (degreeAuxFill f x.1) (degreeAuxFill f x.2)∈G)
    (hLive : ∀ z∈degreeGateHostPlanReplay (degreeGatePairMap (degreeAuxFill f) (0,1)) P
      ((List.range' 2 s).map (degreeAuxFill f)),
      canonicalEdge z.1.1 z.2∈G ∧ canonicalEdge z.1.2 z.2∈G) :
    degreeAuxPhysicalMotif (insert x (degreeGateSlotTemplate (degreeGateSymbolicParents P s))) f
      ⊆ G.toFinset := by
  intro e he
  obtain ⟨g,hg,rfl⟩ := mem_image.mp he
  apply List.mem_toFinset.mpr
  rcases mem_insert.mp hg with rfl|hg
  · exact hChord
  · rcases mem_insert.mp hg with rfl|hg
    · exact hRoot
    · obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp hg
      have hi : i.val < (degreeGateSymbolicTrace P s).length := by simp [degreeGateSymbolicTrace]
      let a := (degreeGateSymbolicTrace P s)[i.val]
      have ha : a∈degreeGateSymbolicTrace P s := List.getElem_mem hi
      have hMap : degreeGatePlanRelabel (degreeAuxFill f) a∈
          degreeGateHostPlanReplay (degreeGatePairMap (degreeAuxFill f) (0,1)) P
            ((List.range' 2 s).map (degreeAuxFill f)) := by
        rw [degree_gate_host_plan_replay_relabel]
        exact List.mem_map.mpr ⟨a,ha,rfl⟩
      have hReal := hLive _ hMap
      have hEq₁ : a.1=degreeGateSymbolicParents P s i := rfl
      have hEq₂ : a.2=i.val+2 := degree_gate_symbolic_birth_label P s i
      change _ at hReal
      obtain ⟨h1,h2⟩ := hReal
      change canonicalEdge (degreeAuxFill f a.1.1) (degreeAuxFill f a.2)∈G at h1
      change canonicalEdge (degreeAuxFill f a.1.2) (degreeAuxFill f a.2)∈G at h2
      rw [hEq₁,hEq₂] at h1 h2
      cases b
      · exact h2
      · exact h1

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
