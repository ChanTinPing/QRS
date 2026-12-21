module

public import BookJointSurvivalBipartitePlane
@[expose] public section

/-! A reversible retained shape uses one birth-label stream and one
external-root dictionary stream. The role stream is binary. These three
streams are read in plane order, without storing enrollment interleavings. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

structure ShapeStreams (N R : Type*) where
  newborn : List N
  root : List R
  role : List Bool

def ShapeStreams.empty {N R : Type*} : ShapeStreams N R := ⟨[],[],[]⟩

def ShapeStreams.cat {N R : Type*} (a b : ShapeStreams N R) : ShapeStreams N R :=
  ⟨a.newborn ++ b.newborn,a.root ++ b.root,a.role ++ b.role⟩

@[simp] theorem ShapeStreams.empty_cat {N R : Type*} (a : ShapeStreams N R) :
    ShapeStreams.empty.cat a = a := by cases a; rfl

theorem ShapeStreams.cat_assoc {N R : Type*} (a b c : ShapeStreams N R) :
    (a.cat b).cat c = a.cat (b.cat c) := by
  cases a
  cases b
  cases c
  simp [ShapeStreams.cat,List.append_assoc]

def LabelledPlane.streams {α N R : Type*} (word : α → ShapeStreams N R) :
    LabelledPlane α → ShapeStreams N R
  | .nil => ShapeStreams.empty
  | .cons x c s => (word x).cat ((c.streams word).cat (s.streams word))

def LabelledPlane.mapNodes {α β : Type*} (g : α → β) : LabelledPlane α → LabelledPlane β
  | .nil => .nil
  | .cons x c s => .cons (g x) (c.mapNodes g) (s.mapNodes g)

def shapeRead {N R V : Type*} (step : Option V → ShapeStreams N R → Option (V × ShapeStreams N R)) :
    PlaneForest → Option V → ShapeStreams N R → Option (LabelledPlane V × ShapeStreams N R)
  | .nil, _, w => some (.nil,w)
  | .cons c s, p, w => do
    let (x,w₁) ← step p w
    let (l,w₂) ← shapeRead step c (some x) w₁
    let (r,w₃) ← shapeRead step s p w₂
    pure (.cons x l r,w₃)

theorem shapeRead_entries {α N R V : Type*}
    (step : Option V → ShapeStreams N R → Option (V × ShapeStreams N R))
    (g : α → V) (word : α → ShapeStreams N R) (F : LabelledPlane α)
    (p : Option α) (rest : ShapeStreams N R)
    (h : ∀ x p' rest', (x,p') ∈ F.entries p →
      step (p'.map g) ((word x).cat rest') = some (g x,rest')) :
    shapeRead step F.shape (p.map g) ((F.streams word).cat rest) =
      some (F.mapNodes g,rest) := by
  induction F generalizing p rest with
  | nil => simp [shapeRead,LabelledPlane.shape,LabelledPlane.streams,LabelledPlane.mapNodes]
  | cons x c s hc hs =>
    have hC : ∀ y p' rest', (y,p') ∈ c.entries (some x) →
        step (p'.map g) ((word y).cat rest') = some (g y,rest') := by
      intro y p' rest' hy
      exact h y p' rest' (List.mem_cons_of_mem _ (List.mem_append_left _ hy))
    have hS : ∀ y p' rest', (y,p') ∈ s.entries p →
        step (p'.map g) ((word y).cat rest') = some (g y,rest') := by
      intro y p' rest' hy
      exact h y p' rest' (List.mem_cons_of_mem _ (List.mem_append_right _ hy))
    have hX := h x p ((c.streams word).cat ((s.streams word).cat rest)) List.mem_cons_self
    simp only [LabelledPlane.shape,LabelledPlane.streams,ShapeStreams.cat_assoc,
      shapeRead,hX]
    have hCC := hc (some x) ((s.streams word).cat rest) hC
    change shapeRead step c.shape (some (g x)) ((c.streams word).cat ((s.streams word).cat rest)) =
      some (c.mapNodes g,(s.streams word).cat rest) at hCC
    change (shapeRead step c.shape (some (g x)) ((c.streams word).cat ((s.streams word).cat rest)) >>= fun l =>
      shapeRead step s.shape (p.map g) l.2 >>= fun r =>
      some (LabelledPlane.cons (g x) l.1 r.1,r.2)) = _
    rw [hCC]
    change (shapeRead step s.shape (p.map g) ((s.streams word).cat rest) >>= fun r =>
      some (LabelledPlane.cons (g x) (c.mapNodes g) r.1,r.2)) = _
    rw [hs p rest hS]
    rfl

abbrev PhysicalShapeNode := Edge ⊕ (ℕ × Edge)

noncomputable def physicalShapeStep {N R : Type*} (label : N → ℕ) (rootEdge : R → Edge) :
    Option PhysicalShapeNode → ShapeStreams N R → Option (PhysicalShapeNode × ShapeStreams N R)
  | none, ⟨v,r :: rs,b⟩ => some (.inl (rootEdge r),⟨v,rs,b⟩)
  | some (.inl p), ⟨v :: vs,r,b⟩ => some (.inr (label v,p),⟨vs,r,b⟩)
  | some (.inr (v,p)), ⟨ns,r,b :: bs⟩ =>
    some (.inl (edge v (if b then p.2 else p.1)),⟨ns,r,bs⟩)
  | _, _ => none

def BirthLog.visibleShapeNode {m : ℕ} (L : BirthLog m) : (Edge ⊕ Fin m) → PhysicalShapeNode
  | .inl e => .inl e
  | .inr i => .inr (L.label i,L.pivot i)

noncomputable def BirthLog.shapeWord {m : ℕ} (L : BirthLog m) {N R : Type*}
    (born : Fin m → N) (rootRef : Edge → R) :
    (Edge ⊕ Fin m) → ShapeStreams N R
  | .inr i => ⟨[born i],[],[]⟩
  | .inl e =>
    match L.birthCode e with
    | none => ⟨[],[rootRef e],[]⟩
    | some p => ⟨[],[],[decide (edge (L.label p.1) (L.pivot p.1).1 ≠ e)]⟩

theorem BirthLog.visible_resource_from_role {m : ℕ} (L : BirthLog m) {i : Fin m} {b : Bool}
    {e : Edge} (he : L.bornEdge i b = e) :
    edge (L.label i) (if decide (edge (L.label i) (L.pivot i).1 ≠ e) then
      (L.pivot i).2 else (L.pivot i).1) = e := by
  have hp : edge (L.label i) (L.pivot i).1 = e ∨ edge (L.label i) (L.pivot i).2 = e := by
    unfold BirthLog.pivot
    rcases le_total (L.parent i false) (L.parent i true) with h | h
    · rw [edge_of_le h]
      cases b
      · exact Or.inl he
      · exact Or.inr he
    · rw [edge_comm (L.parent i false),edge_of_le h]
      cases b
      · exact Or.inr he
      · exact Or.inl he
  by_cases h : edge (L.label i) (L.pivot i).1 = e
  · simp [h]
  · simpa [h] using hp.resolve_left h

theorem BirthLog.decode_actual_plane {m : ℕ} (L : BirthLog m) {N R : Type*}
    (born : Fin m → N) (rootRef : Edge → R)
    (label : N → ℕ) (rootEdge : R → Edge)
    (F : LabelledPlane (Edge ⊕ Fin m)) (rest : ShapeStreams N R)
    (hP : ∀ x p, (x,p) ∈ F.entries none → L.bipartiteParent x = p)
    (hBirth : ∀ i, (.inr i : Edge ⊕ Fin m) ∈ F.preorder → label (born i) = L.label i)
    (hRoot : ∀ e, ((.inl e : Edge ⊕ Fin m),none) ∈ F.entries none → rootEdge (rootRef e) = e) :
    shapeRead (physicalShapeStep label rootEdge) F.shape none ((F.streams (L.shapeWord born rootRef)).cat rest) =
      some (F.mapNodes L.visibleShapeNode,rest) := by
  refine shapeRead_entries _ _ _ F none rest fun x p rem hx => ?_
  obtain ⟨v,r,b⟩ := rem
  have hh := hP x p hx
  subst p
  cases x with
  | inr i =>
    have hi := hBirth i ((F.entries_map_fst none) ▸ List.mem_map_of_mem (f := Prod.fst) hx)
    simp [BirthLog.bipartiteParent,BirthLog.visibleShapeNode,BirthLog.shapeWord,
      ShapeStreams.cat,physicalShapeStep,hi]
  | inl e =>
    cases hC : L.birthCode e with
    | none =>
      have hx' : ((.inl e : Edge ⊕ Fin m),none) ∈ F.entries none := by
        simpa [BirthLog.bipartiteParent,hC] using hx
      simp [BirthLog.bipartiteParent,BirthLog.visibleShapeNode,BirthLog.shapeWord,hC,
        ShapeStreams.cat,physicalShapeStep,hRoot e hx']
    | some q =>
      have he := L.visible_resource_from_role ((L.birthCode_spec e q).mp hC)
      simpa [BirthLog.bipartiteParent,BirthLog.visibleShapeNode,BirthLog.shapeWord,hC,
        ShapeStreams.cat,physicalShapeStep] using he

end JSP960.BookJointSurvival
