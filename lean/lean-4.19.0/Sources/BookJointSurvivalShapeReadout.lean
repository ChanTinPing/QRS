module

public import BookJointSurvivalShapeDictionary
@[expose] public section

/-! A decoded plane code determines its actual labelled support. Unused
twin spokes are reconstructed from their birth label and pivot. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

def LabelledPlane.visibleBirthList (F : LabelledPlane PhysicalShapeNode) : List (ℕ × Edge) :=
  F.preorder.filterMap (fun
    | .inl _ => none
    | .inr a => some a)

def cornersToEdges {j : ℕ} (point : Fin j × Bool → ℕ) : Finset Edge :=
  Finset.univ.image fun i : Fin j => edge (point (i,false)) (point (i,true))

noncomputable def LabelledPlane.decodedScaffold (F : LabelledPlane PhysicalShapeNode)
    (seed extras : Finset Edge) : Finset Edge :=
  seed ∪ (F.visibleBirthList.toFinset.biUnion
    (fun x => {edge x.1 x.2.1,edge x.1 x.2.2})) ∪ extras

theorem LabelledPlane.mapNodes_preorder {α β : Type*} (F : LabelledPlane α) (g : α → β) :
    (F.mapNodes g).preorder = F.preorder.map g := by
  induction F with
  | nil => rfl
  | cons x c s ihc ihs =>
    simp [LabelledPlane.mapNodes,LabelledPlane.preorder,ihc,ihs]

theorem LabelledPlane.mapNodes_entries {α β : Type*} (F : LabelledPlane α) (g : α → β)
    (p : Option α) :
    (F.mapNodes g).entries (p.map g) =
      (F.entries p).map (fun a => (g a.1,a.2.map g)) := by
  induction F generalizing p with
  | nil => rfl
  | cons x c s ihc ihs =>
    have hc := ihc (some x)
    change (c.mapNodes g).entries (some (g x)) =
      (c.entries (some x)).map (fun a => (g a.1,a.2.map g)) at hc
    simp [LabelledPlane.mapNodes,LabelledPlane.entries,hc,ihs]

theorem BirthLog.visibleBirthList_mem {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention marks).nodes ∧ L.bipartiteParent x = p)
    (a : ℕ × Edge) :
    a ∈ (F.mapNodes L.visibleShapeNode).visibleBirthList ↔
      ∃ i ∈ L.retainedBirths marks, (L.label i,L.pivot i) = a := by
  have hB (i : Fin m) : (.inr i : Edge ⊕ Fin m) ∈ F.preorder ↔ i ∈ L.retainedBirths marks := by
    rw [F.mem_preorder_iff none]
    simp [hT,BirthLog.bipartiteRetention,edgeNodeEmbedding,birthNodeEmbedding]
  rw [LabelledPlane.visibleBirthList,LabelledPlane.mapNodes_preorder,List.mem_filterMap]
  constructor
  · rintro ⟨x,hx,hxE⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    cases y with
    | inl e => simp [BirthLog.visibleShapeNode] at hxE
    | inr i => exact ⟨i,(hB i).mp hy,Option.some.inj hxE⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨.inr (L.label i,L.pivot i),
      List.mem_map.mpr ⟨.inr i,(hB i).mpr hi,rfl⟩,congrArg some he⟩

theorem BirthLog.decodedScaffold_eq {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m)) (extras : Finset Edge)
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention marks).nodes ∧ L.bipartiteParent x = p) :
    (F.mapNodes L.visibleShapeNode).decodedScaffold L.seed extras =
      L.scaffold (L.retainedBirths marks) extras := by
  classical
  suffices h : ((F.mapNodes L.visibleShapeNode).visibleBirthList.toFinset.biUnion
      (fun x => {edge x.1 x.2.1,edge x.1 x.2.2})) = L.selectedBirthResources (L.retainedBirths marks) by
    simp only [LabelledPlane.decodedScaffold,BirthLog.scaffold,h]
  have utility (i : Fin m) (x : Edge) :
      x ∈ ({edge (L.label i) (L.pivot i).1,edge (L.label i) (L.pivot i).2} : Finset Edge) ↔
        ∃ b, L.bornEdge i b = x := by
    rcases le_total (L.parent i false) (L.parent i true) with h | h
    · simp [BirthLog.pivot,edge_of_le h,BirthLog.bornEdge,eq_comm]
    · rw [show L.pivot i = (L.parent i true,L.parent i false) by
        unfold BirthLog.pivot; rw [edge_comm,edge_of_le h]]
      simp [BirthLog.bornEdge,eq_comm,or_comm]
  ext x
  simp only [Finset.mem_biUnion,List.mem_toFinset,L.visibleBirthList_mem marks F hT,
    BirthLog.selectedBirthResources,Finset.mem_image,Finset.mem_product,Finset.mem_univ,and_true]
  constructor
  · rintro ⟨b,⟨i,hi,rfl⟩,hx⟩
    obtain ⟨q,hq⟩ := (utility i x).mp hx
    exact ⟨(i,q),hi,hq⟩
  · rintro ⟨⟨i,q⟩,hi,he⟩
    exact ⟨(L.label i,L.pivot i),⟨i,hi,rfl⟩,(utility i x).mpr ⟨q,he⟩⟩

end JSP960.BookJointSurvival
