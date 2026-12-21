module

public import BookJointSurvivalCausal
@[expose] public section

/-! In a zero-extra chronological prefix a nonfresh invocation already
certifies a repeated *physical* read at different logical addresses.
Thus until the first repeated read, all genuine invocations are births. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual PhysicalInvocation
open scoped List

variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

theorem Causal.prefix {next : O → C} {s : Ready C O} {xs ys : List (Action C O)}
    (h : Causal next s (xs++ys)) : Causal next s xs := by
  induction xs generalizing s with
  | nil => exact .nil _
  | cons a xs ih =>
    cases h with
    | cons hq ht => exact .cons hq (ih ht)

theorem Chronology.at_invoke {seen : Finset ℕ} {early late : List (Action C O)}
    {c : C} {o : O} (h : Chronology P seen (early++Action.invoke c o::late)) :
    o ∈ P.catalog c ∧ coversFocus (advance P seen early) (P.data c).focus := by
  induction early generalizing seen with
  | nil =>
    cases h with
    | next hh hC hF _ =>
      rcases hh with hh | hh
      · cases hh
      · cases hh
        exact ⟨hC,hF⟩
  | cons a early ih =>
    cases h with
    | next _ _ _ ht => exact ih ht

@[simp] theorem mem_invocations_iff {xs : List (Action C O)} {c : C} {o : O} :
    (c,o) ∈ invocations xs ↔ Action.invoke c o ∈ xs := by
  induction xs with
  | nil => simp [invocations]
  | cons a xs ih =>
    cases a <;> simp [ih,Action.invoke.injEq,Prod.mk.injEq]

theorem Chronology.birthFace_was_invoked
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} (h : Chronology P seen xs)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    {T : Offer} (hBirth : (h.birthLog P hHost hCanon hSeed).asEnrollment.birthFace T) :
    ∃ c o, Action.invoke c o ∈ xs ∧ P.kind o = T := by
  obtain ⟨v,hv,hV⟩ := (h.invoked_legal P hHost).birthFace_of_invocation hCanon hSeed hBirth
  have hm := (firstIntroductions_sublist _ _).subset hv
  obtain ⟨⟨c,o⟩,hc,he⟩ := List.mem_map.mp hm
  have hE := mem_invocations_iff.mp hc
  have hsplit := List.append_of_mem hE
  obtain ⟨early,late,heq⟩ := hsplit
  have hh := (heq ▸ h : Chronology P seen (early ++ Action.invoke c o :: late)).at_invoke P
  exact ⟨c,o,hE,((visit_spec P hh.1).1).symm.trans ((congrArg PivotVisit.face he).trans hV)⟩

/-- The first old-label invocation in the zero-extra case is not an
additional kind of defect. Before invoking it, two different reads of
the same physical type have already occurred. The chronological
uniqueness premise only rules out revisiting the same logical address. -/
theorem old_invoke_forces_repeat_before
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {early late : List (Action C O)}
    {roots : Set C} {c : C} {o : O}
    (h : Chronology P seen (early++Action.invoke c o::late))
    (hCausal : Causal P.next (roots,∅) (early++Action.invoke c o::late))
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hSeed : seed ⊆ within seen g.toFinset)
    (hEx : extraSnapshot P seed seen early = ∅)
    (hEnable : enabled seed (P.kind o) = true)
    (hNewAddress : Action.invoke c o ∉ early)
    (hOldLabel : (visit P c o).third ∈ advance P seen early) :
    ∃ d p, Action.read c o ∈ early ∧ Action.read d p ∈ early ∧
      (d,p) ≠ (c,o) ∧ P.kind p = P.kind o := by
  let pre := h.prefix P
  let L := pre.birthLog P hHost hCanon hSeed
  have hExtra : L.extra = ∅ := (pre.extraSnapshot_eq P hHost hCanon hSeed).symm.trans hEx
  have hEn : L.enrolled = advance P seen early := pre.birthLog_enrolled P hHost hCanon hSeed
  obtain ⟨hO,hF⟩ := h.at_invoke P
  have hV := visit_spec P hO
  have hA := hF _ hV.2
  have hknown : faceVerts (P.kind o) ⊆ L.enrolled := by
    rw [← hV.1,(visit P c o).verts,hEn]
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hOldLabel
    · exact hA.1
    · exact hA.2
  have hRegistered := L.known_face_registered (P.kind o) (hHost _ (P.sound _ _ hO).1) hknown
  have hBirth : L.asEnrollment.birthFace (P.kind o) := by
    by_contra hB
    obtain ⟨e,_,hex⟩ := exceptional_has_extra ⟨hRegistered,hEnable⟩ hB
    change e ∈ L.extra at hex
    simp [hExtra] at hex
  obtain ⟨d,p,hm,he⟩ := pre.birthFace_was_invoked P hHost hCanon hSeed hBirth
  have hPre : Causal P.next (roots,∅) early := hCausal.prefix
  obtain ⟨a,b,hx⟩ := List.append_of_mem hm
  have hPrev : Action.read d p ∈ early := by
    rw [hx]
    rw [hx] at hPre
    exact List.mem_append_left _ hPre.invoke_has_read
  refine ⟨d,p,hCausal.invoke_has_read,hPrev,?_,he⟩
  intro hh
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
  exact hNewAddress hm

end JSP960.BookJointSurvival.Timeline
