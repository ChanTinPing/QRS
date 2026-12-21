module

public import TrueFourCyclePreplantedFirstAlias
public import BookJointSurvivalExtraMarkedGeometry
@[expose] public section

/-! The entire planted core retains its physical internal types. A
native paid assay starts from two newly born spokes; its forward calls
can never use a type contained wholly in the planted seed. Admission
and forward orientation are proved together, without globally disabling
any internal clocks. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation InvocationProgram
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {O C : Type*} {g : Graph} {os : List Offer}

theorem retained_assay_forward_preplanted (P : Presentation O C g os)
    {m : ℕ} (L : BirthLog m) (core : Finset Edge)
    (all : Finset Offer) (hM : L.repairMarks all ⊆ core)
    (hClosed : ∀ e ∈ core, ∀ p, L.resourceParent e = some p → p ∈ core)
    {root : C} {xs : List (Action C O)} {seen : Finset ℕ}
    (h : Chronology P seen xs) (hc : Causal P.next ({root},∅) xs)
    (hNative : NativeFocus P L all root)
    (hFresh : ∀ e∈(P.data root).focus,e∉L.seed)
    (hAll : ∀ c o, Action.invoke c o ∈ xs →
      P.kind o ∈ all ∧ (∀ z∈faceVerts (P.kind o),z∈L.enrolled) ∧
      faceEdges (P.kind o) ⊆ L.host)
    (hKinds : ∀ c o,Action.invoke c o∈xs → enabled L.seed (P.kind o)=true ∨ faceEdges (P.kind o)⊆L.seed)
    (hOutside : ∀ c o, Action.invoke c o ∈ xs → outsideCanonical P L core c)
    (hRootExclude : ∀ o, Action.invoke root o ∈ xs → ∀ i : Fin m,
      faceVerts (P.kind o) = L.birthVertices i →
      edge (L.parent i false) (L.parent i true) ∈ (P.data root).focus →
      ∀ b, L.bornEdge i b ∉ core) :
    (∀ c o, Action.invoke c o∈xs → P.kind o ∈ all ∧ L.asEnrollment.admitted (P.kind o)) ∧
    (∀ c o, Action.invoke c o∈xs → ∀ e∈(P.data c).focus,e∉L.seed) := by
  let G := fun c => c=root ∨ (OutsideCaller P L core c ∧ ∀ e∈(P.data c).focus,e∉L.seed)
  have hCat (c : C) (o : O) (ho : Action.invoke c o∈xs) : o∈P.catalog c := by
    obtain ⟨u,v,hE⟩ := List.append_of_mem ho
    exact ((hE ▸ h : Chronology P seen (u++Action.invoke c o::v)).at_invoke P).1
  have hGNon (c : C) (hG : G c) : ∀ e∈(P.data c).focus,e∉L.seed := by
    rcases hG with rfl|hG
    · exact hFresh
    · exact hG.2
  have hAd (c : C) (o : O) (ho : Action.invoke c o∈xs) (hG : G c) :
      P.kind o∈all ∧ L.asEnrollment.admitted (P.kind o) := by
    obtain ⟨hT,hVerts,hHost⟩ := hAll c o ho
    obtain ⟨f,hf,hfT⟩ := (P.sound c o (hCat c o ho)).2.2
    have hEnabled := (hKinds c o ho).resolve_right (fun hS => hGNon c hG f hf (hS (mem_faceEdges.mpr hfT)))
    exact ⟨hT,L.known_face_registered _ hHost hVerts,hEnabled⟩
  have hStep (c : C) (o : O) (ho : Action.invoke c o∈xs) (hG : G c) : G (P.next o) := by
    have hNF : NativeFocus P L all c := by
      rcases hG with rfl|hG
      · exact hNative
      · exact outside_native_focus P L all hM hG.1 (hOutside c o ho)
    obtain ⟨i,hi,hp,hf⟩ := native_unmarked_children P L all (hCat c o ho)
      (hAd c o ho hG).1 (hAd c o ho hG).2 hNF
    have hNew (b : Bool) : L.bornEdge i b∉core := by
      rcases hG with rfl|hG
      · exact hRootExclude o ho i hi hp b
      · intro hIn
        exact (hG.1 _ hp).2 (hClosed _ hIn _ (L.resourceParent_birth i b))
    refine Or.inr ⟨?_,?_⟩
    · intro e he
      rw [hf] at he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl
      · exact ⟨L.bornEdge_ordinary i false,hNew false⟩
      · exact ⟨L.bornEdge_ordinary i true,hNew true⟩
    · intro e he
      rw [hf] at he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl
      · exact L.bornEdge_not_seed i false
      · exact L.bornEdge_not_seed i true
  have hGood := hc.good_callers (G:=G) (⟨fun _ hh=>Or.inl hh,by simp⟩ : ReadyGood G ({root},∅)) hStep
  exact ⟨fun c o ho=>hAd c o ho (hGood.2 c o ho),fun c o ho=>hGNon c (hGood.2 c o ho)⟩

end
end JSP960.TrueFourCycle

