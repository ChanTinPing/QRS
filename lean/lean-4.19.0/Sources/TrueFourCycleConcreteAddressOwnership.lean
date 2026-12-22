module

public import TrueFourCycleActualBraceNoConflict
public import TrueFourCycleTriangleSeed
@[expose] public section

/-! No abstract owner assumption is needed for chronological
addresses of the actual physical presentation. Each genuine catalog
address supplies a host focal resource. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def actualAddressOwner {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (fallback : HostEdge g) (o : Address Root g os B) : HostEdge g := by
  classical
  exact if h : ∃ e : HostEdge g, e ∈ o.1.focus ∧ e.val ∈ faceEdges o.2.val then
    Classical.choose h else fallback

theorem actualAddressOwner_spec {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (fallback : HostEdge g) {c : Call Root g os B} {o : Address Root g os B}
    (ho : o ∈ catalog c) :
    (actualAddressOwner fallback o).val ∈ (physicalCall c).focus ∧
      (actualAddressOwner fallback o).val ∈ faceEdges o.2.val := by
  classical
  have h0 := catalog_mem.mp ho
  obtain ⟨e,he,heF⟩ := h0.2.2
  obtain ⟨f,hf,hef⟩ := Finset.mem_map.mp he
  have hf' : f ∈ o.1.focus := h0.1.symm ▸ hf
  change f.val = e at hef
  have hFF : f.val ∈ faceEdges o.2.val := by rw [hef]; exact mem_faceEdges.mpr heF
  have h : ∃ e : HostEdge g, e ∈ o.1.focus ∧ e.val ∈ faceEdges o.2.val := ⟨f,hf',hFF⟩
  unfold actualAddressOwner
  rw [dite_eq_left h]
  have hC := Classical.choose_spec h
  exact ⟨Finset.mem_map.mpr ⟨Classical.choose h,h0.1 ▸ hC.1,rfl⟩,hC.2⟩

def actualAddressTypeIndex {Root : Type*} {g : Graph} {S : Finset Offer} {B d : ℕ}
    (label : Fin d ≃ S) (o : Address Root g S.toList B) : Fin d :=
  label.symm ⟨o.2.val,(Finset.mem_toList.mp (List.mem_toFinset.mp o.2.property))⟩

theorem actualAddressTypeIndex_labels {Root : Type*} {g : Graph} {S : Finset Offer} {B d : ℕ}
    (label : Fin d ≃ S) (o : Address Root g S.toList B) :
    (label (actualAddressTypeIndex label o)).val = o.2.val := by
  unfold actualAddressTypeIndex
  simp

theorem actualAddressTypeIndex_has_owner {Root : Type*} {g : Graph} {S : Finset Offer} {B : ℕ}
    (hinit : ∀ T ∈ S.toList, Eligible g T) (fallback : HostEdge g)
    (c : Call Root g S.toList B) (o : Address Root g S.toList B)
    (ho : o ∈ (actualPresentation Root g S.toList B hinit).catalog c) :
    (actualAddressOwner fallback o).val ∈
        ((actualPresentation Root g S.toList B hinit).data c).focus ∧
      (actualAddressOwner fallback o).val ∈ faceEdges
        ((actualPresentation Root g S.toList B hinit).kind o) :=
  actualAddressOwner_spec fallback ho

theorem triangle_seed_supported (T : Offer) (g : Graph) (hT : Eligible g T) :
    faceEdges T ⊆ within (faceVerts T) g.toFinset := by
  intro e he
  have hEnds := face_edge_endpoints he
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
    ((eligible_iff_edges.mp hT) e (mem_faceEdges.mp he)),hEnds⟩

theorem sole_disabled_gate_retains_enabled_seed (T : Offer) (S : Finset Offer)
    (U : Offer) (hU : U ∈ (S.erase T).toList) : enabled (faceEdges T) U = true :=
  (triangleSeed_enabled_iff_ne T U).mpr (Finset.mem_erase.mp (Finset.mem_toList.mp hU)).1

end
end JSP960.TrueFourCycle

