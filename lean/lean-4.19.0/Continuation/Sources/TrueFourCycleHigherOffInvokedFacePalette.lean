module

public import TrueFourCycleHigherOffCausalPalette
public import TrueFourCycleHigherOffExtraLaterBirth
public import BookJointSurvivalZeroExtra
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped Classical
noncomputable section

theorem higher_off_actual_invoked_face_registered {O C : Type*}
    {g : Graph} {os : List Offer} (P : Presentation O C g os)
    {seen : Finset ℕ} {xs : List (Action C O)} (H : Chronology P seen xs)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) {seed : Finset Edge}
    (hSeed : seed⊆within seen g.toFinset)
    {c : C} {o : O} (hInvoke : Action.invoke c o∈xs) :
    let L := H.birthLog P hHost hCanon hSeed
    o∈P.catalog c ∧ faceEdges (P.kind o)⊆L.ordinary ∪ L.extra := by
  intro L
  obtain ⟨pre,post,hSplit⟩ := List.append_of_mem hInvoke
  have H' : Chronology P seen (pre++Action.invoke c o::post) := hSplit ▸ H
  obtain ⟨ho,hCovers⟩ := H'.at_invoke P
  let v := visit P c o
  have hV := visit_spec P ho
  have hCorners := hCovers _ hV.2
  have hSeen : faceVerts (P.kind o)⊆advance P seen xs := by
    rw [←hV.1,v.verts,hSplit,advance_append,advance_cons,stepSeen_invoke]
    apply Finset.Subset.trans _ (advance_extends P _ _)
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hCorners.1
    · exact Finset.mem_insert_of_mem hCorners.2
  have hEnr : L.enrolled=advance P seen xs := H.birthLog_enrolled P hHost hCanon hSeed
  exact ⟨ho,L.known_face_registered _ (hHost _ (P.sound c o ho).1) (hEnr.symm ▸ hSeen)⟩

/-- One actually entered child's complete focus stays in the root
palette as soon as colours on that physical face are joined. -/
theorem higher_off_invoked_face_palette_child {O C K : Type*}
    {g : Graph} {os : List Offer} (P : Presentation O C g os)
    (colour : Edge→K) (block : Set K) (rootColour : K) {c : C} {o : O}
    (ho : o∈P.catalog c)
    (hCurrent : ∀ e∈(P.data c).focus,higherPaletteStep block rootColour (colour e))
    (hFace : ∀ e∈faceEdges (P.kind o),∀ f∈faceEdges (P.kind o),
      higherPaletteStep block (colour e) (colour f)) :
    ∀ f∈(P.data (P.next o)).focus,higherPaletteStep block rootColour (colour f) := by
  obtain ⟨e,he,hE⟩ := (P.sound c o ho).2.2
  intro f hf
  have hfF : f∈faceEdges (P.kind o) := by
    rw [P.childFocus c o ho] at hf
    exact (Finset.mem_sdiff.mp hf).1
  exact higher_palette_step_trans block (hCurrent e he)
    (hFace e (mem_faceEdges.mpr hE) f hfF)

theorem higher_off_actual_read_has_registered_focus {O C : Type*}
    {g : Graph} {os : List Offer} (P : Presentation O C g os)
    {seen : Finset ℕ} {xs : List (Action C O)} (H : Chronology P seen xs)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) {seed : Finset Edge}
    (hSeed : seed⊆within seen g.toFinset)
    {c : C} {o : O} (hRead : Action.read c o∈xs) :
    let L := H.birthLog P hHost hCanon hSeed
    o∈P.catalog c ∧ ∃ e∈(P.data c).focus,
      e∈faceEdges (P.kind o) ∧ e∈L.ordinary∪L.extra := by
  intro L
  obtain ⟨pre,post,hSplit⟩ := List.append_of_mem hRead
  have H' : Chronology P seen (pre++Action.read c o::post) := hSplit ▸ H
  obtain ⟨ho,hCovers⟩ := H'.at_read P
  obtain ⟨e,he,hF⟩ := (P.sound c o ho).2.2
  have hAdvance : advance P seen pre⊆L.enrolled := by
    rw [H.birthLog_enrolled P hHost hCanon hSeed,hSplit,advance_append]
    exact advance_extends P _ _
  have heV := (hCovers.mono hAdvance) e he
  have hReg : e∈L.ordinary∪L.extra := by
    rw [L.enrolled_partition]
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (P.focusInHost c e he),heV.1,heV.2⟩
  exact ⟨ho,e,he,mem_faceEdges.mpr hF,hReg⟩

/-- A shared actual read, whether or not followed by an invocation,
cannot link different roots outside the exceptional palette block.
The only geometric hypothesis is the true registered-face palette. -/
theorem higher_off_actual_shared_eager_palette
    {O C K : Type*} {g : Graph} {os : List Offer} (P : Presentation O C g os)
    {seen : Finset ℕ} {xs : List (Action C O)} (H : Chronology P seen xs)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) {seed : Finset Edge}
    (hSeed : seed⊆within seen g.toFinset)
    (colour : Edge→K) (block : Set K) (a b : K)
    {c d : C} {o q : O} (ho : Action.read c o∈xs) (hq : Action.read d q∈xs)
    (hType : P.kind o=P.kind q)
    (ha : ∀ e∈(P.data c).focus,higherPaletteStep block a (colour e))
    (hb : ∀ e∈(P.data d).focus,higherPaletteStep block b (colour e))
    (hFace : let L := H.birthLog P hHost hCanon hSeed
      faceEdges (P.kind o)⊆L.ordinary∪L.extra →
      ∀ e∈faceEdges (P.kind o),∀ f∈faceEdges (P.kind o),
        higherPaletteStep block (colour e) (colour f)) :
    higherPaletteStep block a b := by
  obtain ⟨hOc,e,he,heF,heB⟩ :=
    higher_off_actual_read_has_registered_focus P H hHost hCanon hSeed ho
  obtain ⟨_,f,hf,hfF,hfB⟩ :=
    higher_off_actual_read_has_registered_focus P H hHost hCanon hSeed hq
  have hfF' : f∈faceEdges (P.kind o) := hType.symm ▸ hfF
  have hBridge : higherPaletteStep block (colour e) (colour f) := by
    by_cases hh : e=f
    · exact Or.inl (congrArg colour hh)
    · exact hFace (higher_off_shared_eager_face_registered _ _ heF hfF' hh heB hfB
        (hHost _ (P.sound c o hOc).1)) e heF f hfF'
  have hRev : higherPaletteStep block (colour f) b := by
    rcases hb f hf with h|⟨hbB,hfB⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hfB,hbB⟩
  exact higher_palette_step_trans block (higher_palette_step_trans block (ha e he) hBridge) hRev

#print axioms higher_off_actual_shared_eager_palette
#print axioms higher_off_actual_invoked_face_registered
#print axioms higher_off_invoked_face_palette_child
end
end JSP960.TrueFourCycle
