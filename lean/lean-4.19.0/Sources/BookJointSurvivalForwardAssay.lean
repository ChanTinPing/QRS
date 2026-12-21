module

public import BookJointSurvivalForwardOwnership
@[expose] public section

/-! A native ordinary unmarked focus expands only forward in the
physical birth forest. At an eligible cutoff the sole retained spine
child is not invoked; all later callers remain outside the retained
core and inherit true ordinary ancestry. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual PhysicalInvocation InvocationProgram

variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

def NativeFocus {m : ℕ} (L : BirthLog m) (offers : Finset Offer) (c : C) : Prop :=
  ∀ e ∈ (P.data c).focus, e ∈ L.ordinary ∧ e ∉ L.repairMarks offers ∧
    (e ∉ L.seed → ∃ T, (P.data c).parent = some T ∧ L.ownsType e T)

theorem native_unmarked_children {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    {c : C} {o : O} (ho : o ∈ P.catalog c) (ht : P.kind o ∈ offers)
    (hAd : L.asEnrollment.admitted (P.kind o)) (hC : NativeFocus P L offers c) :
    ∃ i : Fin m, faceVerts (P.kind o) = L.birthVertices i ∧
      edge (L.parent i false) (L.parent i true) ∈ (P.data c).focus ∧
      (P.data (P.next o)).focus = {L.bornEdge i false,L.bornEdge i true} := by
  obtain ⟨f,hf,hft⟩ := (P.sound c o ho).2.2
  have hF := hC f hf
  have hB : L.asEnrollment.birthFace (P.kind o) := by
    by_contra hNot
    exact hF.2.1 (Finset.mem_union_left _
      (exceptional_ordinary_contact_marked ht hAd hNot (mem_faceEdges.mpr hft) hF.1))
  obtain ⟨i,hi⟩ := L.birthFace_index hB
  have hEdges := L.birthFace_edges i hi
  have hNone (b : Bool) : L.bornEdge i b ∉ (P.data c).focus := by
    intro hg
    obtain ⟨T,hPar,hOwn⟩ := (hC _ hg).2.2 (L.bornEdge_not_seed i b)
    have hSame := L.ownsType_unique hOwn ⟨i,b,rfl,hi⟩
    exact (P.sound c o ho).2.1 (hSame ▸ hPar.symm)
  have hfCases : f = edge (L.parent i false) (L.parent i true) ∨
      f = L.bornEdge i false ∨ f = L.bornEdge i true := by
    have hh := mem_faceEdges.mpr hft
    simpa only [hEdges,Finset.mem_insert,Finset.mem_singleton] using hh
  have hp : edge (L.parent i false) (L.parent i true) ∈ (P.data c).focus := by
    rcases hfCases with rfl | h | h
    · exact hf
    · exact (hNone false (h ▸ hf)).elim
    · exact (hNone true (h ▸ hf)).elim
  refine ⟨i,hi,hp,?_⟩
  rw [P.childFocus c o ho]
  change faceEdges (P.kind o) \ _ = _
  rw [hEdges]
  ext e
  simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | h | h,hn⟩
    · exact (hn hp).elim
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl),hNone false⟩
    · exact ⟨Or.inr (Or.inr rfl),hNone true⟩

def OutsideCaller {m : ℕ} (L : BirthLog m) (core : Finset Edge) (c : C) : Prop :=
  ∀ e ∈ (P.data c).focus, e ∈ L.ordinary ∧ e ∉ core

theorem outside_native_focus {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    {core : Finset Edge} (hM : L.repairMarks offers ⊆ core) {c : C}
    (hC : OutsideCaller P L core c) (hBorn : outsideCanonical P L core c) :
    NativeFocus P L offers c := by
  intro e he
  have h := hC e he
  exact ⟨h.1,(fun hn => h.2 (hM hn)),fun hn => hBorn e he h.1 hn h.2⟩

/-- The root may itself be on the retained ancestry. Its allowed
earlier children do not enter it: any such child would be a forbidden
selected type. The actual native parent omission then propagates to
every outside caller. -/
theorem retained_assay_forward {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    (core : Finset Edge) (hM : L.repairMarks offers ⊆ core)
    (hClosed : ∀ e ∈ core, ∀ p, L.resourceParent e = some p → p ∈ core)
    {root : C} {xs : List (Action C O)} {seen : Finset ℕ}
    (h : Chronology P seen xs) (hc : Causal P.next ({root},∅) xs)
    (hNative : NativeFocus P L offers root)
    (hAd : ∀ c o, Action.invoke c o ∈ xs →
      P.kind o ∈ offers ∧ L.asEnrollment.admitted (P.kind o))
    (hOutside : ∀ c o, Action.invoke c o ∈ xs → outsideCanonical P L core c)
    (hRootExclude : ∀ o, Action.invoke root o ∈ xs → ∀ i : Fin m,
      faceVerts (P.kind o) = L.birthVertices i →
      edge (L.parent i false) (L.parent i true) ∈ (P.data root).focus →
      ∀ b, L.bornEdge i b ∉ core) :
    ForwardEntering P L.asResourceForest xs ∧
    (∀ c o, Action.read c o ∈ xs → (c = root ∨ OutsideCaller P L core c)) ∧
    (∀ c o, Action.invoke c o ∈ xs →
      ∃ i : Fin m, faceVerts (P.kind o) = L.birthVertices i ∧
        edge (L.parent i false) (L.parent i true) ∈ (P.data c).focus ∧
        (P.data (P.next o)).focus = {L.bornEdge i false,L.bornEdge i true} ∧
        OutsideCaller P L core (P.next o)) := by
  let G := fun c => c = root ∨ OutsideCaller P L core c
  have hCat (c : C) (o : O) (ho : Action.invoke c o ∈ xs) : o ∈ P.catalog c := by
    obtain ⟨u,v,hE⟩ := List.append_of_mem ho
    exact ((hE ▸ h : Chronology P seen (u++Action.invoke c o::v)).at_invoke P).1
  have hStep (c : C) (o : O) (ho : Action.invoke c o ∈ xs) (hG : G c) :
      ∃ i : Fin m, faceVerts (P.kind o) = L.birthVertices i ∧
        edge (L.parent i false) (L.parent i true) ∈ (P.data c).focus ∧
        (P.data (P.next o)).focus = {L.bornEdge i false,L.bornEdge i true} ∧
        OutsideCaller P L core (P.next o) := by
    have hNF : NativeFocus P L offers c := by
      rcases hG with rfl | hG
      · exact hNative
      · exact outside_native_focus P L offers hM hG (hOutside c o ho)
    obtain ⟨i,hi,hp,hf⟩ := native_unmarked_children P L offers (hCat c o ho)
      (hAd c o ho).1 (hAd c o ho).2 hNF
    have hNew (b : Bool) : L.bornEdge i b ∉ core := by
      rcases hG with rfl | hG
      · exact hRootExclude o ho i hi hp b
      · intro hIn
        exact (hG _ hp).2 (hClosed _ hIn _ (L.resourceParent_birth i b))
    refine ⟨i,hi,hp,hf,?_⟩
    intro e he
    rw [hf] at he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨L.bornEdge_ordinary i false,hNew false⟩
    · exact ⟨L.bornEdge_ordinary i true,hNew true⟩
  have hGood := hc.good_callers (G:=G)
    (⟨fun _ hc => Or.inl hc,by simp⟩ : ReadyGood G ({root},∅))
    (fun c o ho hG => Or.inr (hStep c o ho hG).choose_spec.2.2.2)
  have hAll := fun c o ho => hStep c o ho (hGood.2 c o ho)
  refine ⟨?_,hGood.1,hAll⟩
  intro c o ho e he
  obtain ⟨i,_,hp,hf,_⟩ := hAll c o ho
  have hES : e ∈ L.asResourceForest.nodes := by
    apply L.ordinaryWithin
    rw [hf] at he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact L.bornEdge_ordinary i false
    · exact L.bornEdge_ordinary i true
  have heParent : L.resourceParent e = some (edge (L.parent i false) (L.parent i true)) := by
    rw [hf] at he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact L.resourceParent_birth i false
    · exact L.resourceParent_birth i true
  let p := edge (L.parent i false) (L.parent i true)
  exact ⟨p,hp,L.asResourceForest.closed e hES p heParent,hES,heParent⟩

end JSP960.BookJointSurvival.Timeline
