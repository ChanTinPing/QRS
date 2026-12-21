module

public import BookJointSurvivalNumericCoverage
@[expose] public section

/-! The finite code determines the retained parent edges and all potential
private pair starts. In particular the choice of a pair's next clock
does not need a chronology coordinate in the entropy count. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

noncomputable def LabelledPlane.visibleResourceSet (F : LabelledPlane PhysicalShapeNode) :
    Finset Edge := (F.preorder.filterMap (fun
      | .inl e => some e
      | .inr _ => none)).toFinset

def LabelledPlane.visibleLink (F : LabelledPlane PhysicalShapeNode) (f e : Edge) : Prop :=
  ∃ v : ℕ, (Sum.inl f,some (Sum.inr (v,e))) ∈ F.entries none

noncomputable def LabelledPlane.visibleSuccessors (F : LabelledPlane PhysicalShapeNode) (e : Edge) :
    Finset Edge := by
  classical
  exact F.visibleResourceSet.filter (fun f => F.visibleLink f e)

def LabelledPlane.visibleChainLink (F : LabelledPlane PhysicalShapeNode) (marks : Finset Edge)
    (e f : Edge) : Prop :=
  e ∈ F.visibleResourceSet ∧ f ∈ F.visibleResourceSet ∧ F.visibleLink f e ∧
    e ∉ marks ∧ (∃ g, F.visibleLink e g) ∧ (F.visibleSuccessors e).card < 2

def physicalBirthSpoke (x : ℕ × Edge) (b : Bool) : Edge :=
  edge x.1 (if b then x.2.2 else x.2.1)

def LabelledPlane.visiblePairCut (F : LabelledPlane PhysicalShapeNode) (marks : Finset Edge)
    (source chosen : ℕ × Edge) : Prop :=
  source ∈ F.visibleBirthList ∧ chosen ∈ F.visibleBirthList ∧
  (∃ d : Bool, physicalBirthSpoke source (!d) ∉ F.visibleResourceSet ∧
    ∃ b : Bool, F.visibleChainLink marks (physicalBirthSpoke source d) (physicalBirthSpoke chosen b))

theorem BirthLog.visibleResources_eq {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention marks).nodes ∧ L.bipartiteParent x = p) :
    (F.mapNodes L.visibleShapeNode).visibleResourceSet = L.asResourceForest.retain marks := by
  classical
  have hR (e : Edge) : (.inl e : Edge ⊕ Fin m) ∈ F.preorder ↔ e ∈ L.asResourceForest.retain marks := by
    rw [F.mem_preorder_iff none]
    simp [hT,BirthLog.bipartiteRetention,edgeNodeEmbedding,birthNodeEmbedding]
  ext e
  rw [LabelledPlane.visibleResourceSet,List.mem_toFinset,LabelledPlane.mapNodes_preorder,List.mem_filterMap]
  constructor
  · rintro ⟨x,hx,hxE⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    cases y with
    | inr i => simp [BirthLog.visibleShapeNode] at hxE
    | inl f => exact (Option.some.inj hxE) ▸ (hR f).mp hy
  · intro he
    exact ⟨.inl e,List.mem_map.mpr ⟨.inl e,(hR e).mpr he,rfl⟩,rfl⟩

theorem BirthLog.visibleLink_iff {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention marks).nodes ∧ L.bipartiteParent x = p)
    (f e : Edge) :
    (F.mapNodes L.visibleShapeNode).visibleLink f e ↔
      f ∈ L.asResourceForest.retain marks ∧ L.resourceParent f = some e := by
  classical
  have hV := F.mapNodes_entries L.visibleShapeNode none
  rw [LabelledPlane.visibleLink,show (none : Option PhysicalShapeNode) = (none : Option (Edge ⊕ Fin m)).map
    L.visibleShapeNode by rfl,hV]
  simp only [List.mem_map,hT]
  constructor
  · rintro ⟨v,⟨x,p⟩,⟨hx,hp⟩,hev⟩
    have heX := congrArg Prod.fst hev
    cases x with
    | inr i => simp [BirthLog.visibleShapeNode] at heX
    | inl g =>
      have heG : g = f := Sum.inl.inj heX
      subst g
      have hf : f ∈ L.asResourceForest.retain marks := by
        simpa [BirthLog.bipartiteRetention,edgeNodeEmbedding,birthNodeEmbedding] using hx
      refine ⟨hf,?_⟩
      have heP := congrArg Prod.snd hev
      rw [← hp] at heP
      cases hc : L.birthCode f with
      | none => simp [BirthLog.bipartiteParent,hc] at heP
      | some q =>
        have he : (L.label q.1,L.pivot q.1) = (v,e) := by
          simpa [BirthLog.bipartiteParent,hc,BirthLog.visibleShapeNode] using heP
        rw [L.parent_is_code,hc]
        exact congrArg some (congrArg Prod.snd he)
  · rintro ⟨hf,he⟩
    cases hc : L.birthCode f with
    | none => simp [L.parent_is_code,hc] at he
    | some q =>
      have heq : L.pivot q.1 = e := by simpa [L.parent_is_code,hc] using he
      refine ⟨L.label q.1,⟨.inl f,some (.inr q.1)⟩,⟨?_,?_⟩,?_⟩
      · simp [BirthLog.bipartiteRetention,edgeNodeEmbedding,birthNodeEmbedding,hf]
      · simp [BirthLog.bipartiteParent,hc]
      · simp [BirthLog.visibleShapeNode,heq]

theorem BirthLog.visibleSuccessors_eq {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention marks).nodes ∧ L.bipartiteParent x = p)
    (e : Edge) :
    (F.mapNodes L.visibleShapeNode).visibleSuccessors e =
      children (L.asResourceForest.retain marks) L.resourceParent e := by
  classical
  ext f
  simp [LabelledPlane.visibleSuccessors,L.visibleResources_eq marks F hT,children,L.visibleLink_iff marks F hT]

theorem BirthLog.visibleChainLink_iff {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention marks).nodes ∧ L.bipartiteParent x = p)
    (e f : Edge) :
    (F.mapNodes L.visibleShapeNode).visibleChainLink marks e f ↔
      (L.asResourceForest.chainForest marks).step e f := by
  classical
  let T := L.asResourceForest
  let R := T.retain marks
  have aux (e : Edge) (he : e ∈ R) :
      e ∉ T.cutpoints marks ↔ e ∉ marks ∧ L.resourceParent e ≠ none ∧
        (children R L.resourceParent e).card < 2 := by
    simp [ResourceForest.cutpoints,roots,branches,R,he,show T.parent = L.resourceParent by rfl]
  have owns (e : Edge) (he : e ∈ R) :
      (∃ g, (F.mapNodes L.visibleShapeNode).visibleLink e g) ↔ L.resourceParent e ≠ none := by
    simp only [L.visibleLink_iff marks F hT]
    change (∃ g, e ∈ R ∧ L.resourceParent e = some g) ↔ _
    cases L.resourceParent e <;> simp [he]
  rw [LabelledPlane.visibleChainLink,L.visibleResources_eq marks F hT,L.visibleSuccessors_eq marks F hT,
    L.visibleLink_iff marks F hT,ResourceForest.step]
  change (e ∈ R ∧ f ∈ R ∧ (f ∈ R ∧ L.resourceParent f = some e) ∧ _) ↔
    e ∈ T.chainNodes marks ∧ f ∈ T.chainNodes marks ∧ T.chainUp marks f = some e
  by_cases hE : e ∈ R
  · rw [T.mem_chainNodes_iff,T.mem_chainNodes_iff,T.chainUp_iff,aux e hE,owns e hE]
    have hfne : L.resourceParent f = some e → L.resourceParent f ≠ none := fun h => by simp [h]
    change (_ ∧ _ ∧ _ ∧ _) ↔
      (e ∈ R ∧ L.resourceParent e ≠ none) ∧ (f ∈ R ∧ L.resourceParent f ≠ none) ∧
      L.resourceParent f = some e ∧ _
    tauto
  · simp [hE,T.mem_chainNodes_iff,R]

theorem BirthLog.canonical_spoke_recovery {m : ℕ} (L : BirthLog m) (i : Fin m) (b : Bool)
    (h : L.parent i false ≤ L.parent i true) :
    physicalBirthSpoke (L.label i,L.pivot i) b = L.bornEdge i b := by
  cases b <;> simp [physicalBirthSpoke,BirthLog.pivot,edge_of_le h,BirthLog.bornEdge]

end JSP960.BookJointSurvival
