module

public import BookJointSurvivalZeroExtra
@[expose] public section

/-! Before any nonfresh invocation, each physical focus resource has a
unique caller. This includes paired child calls and roots sharing
vertices (but not root resources). -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual PhysicalInvocation

variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

def AllFresh (seen : Finset ℕ) (xs : List (Action C O)) : Prop :=
  ∀ early late c o, xs = early++Action.invoke c o::late →
    (visit P c o).third ∉ advance P seen early

def CallerSource (roots : Set C) (xs : List (Action C O)) (c : C) : Prop :=
  c ∈ roots ∨ ∃ d o, Action.invoke d o ∈ xs ∧ P.next o = c

theorem CallerSource.mono {roots : Set C} {xs ys : List (Action C O)} (h : xs ⊆ ys)
    {c : C} (hc : CallerSource P roots xs c) : CallerSource P roots ys c := by
  rcases hc with hc | ⟨d,o,hm,he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨d,o,h hm,he⟩

theorem child_focus_known_after {c : C} {o : O} {seen : Finset ℕ}
    (ho : o ∈ P.catalog c) (hSeen : coversFocus seen (P.data c).focus) :
    coversFocus (insert (visit P c o).third seen) (P.data (P.next o)).focus := by
  apply PivotVisit.covers_child
  · have h := hSeen _ (visit_spec P ho).2
    intro b
    cases b
    · exact h.1
    · exact h.2
  · rw [P.childFocus c o ho,(visit_spec P ho).1]
    exact Finset.sdiff_subset

private theorem edge_both_of_mem {e : Edge} {z y : ℕ} {S : Finset ℕ} (he : edge z y = e)
    (h : e.1 ∈ S ∧ e.2 ∈ S) : z ∈ S := by
  subst e
  rcases le_total z y with hl | hl
  · rw [edge_of_le hl] at h
    exact h.1
  · rw [edge_comm,edge_of_le hl] at h
    exact h.2

theorem fresh_child_not_known
    (hCanon : ∀ e ∈ g, e.1 < e.2)
    {c : C} {o : O} {seen : Finset ℕ} {e : Edge}
    (ho : o ∈ P.catalog c) (hSeen : coversFocus seen (P.data c).focus)
    (hNew : (visit P c o).third ∉ seen) (he : e ∈ (P.data (P.next o)).focus) :
    ¬ (e.1 ∈ seen ∧ e.2 ∈ seen) := by
  rw [fresh_child_is_two_spokes P hCanon ho hSeen hNew] at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  intro h
  rcases he with he | he
  · exact hNew (edge_both_of_mem he.symm h)
  · exact hNew (edge_both_of_mem he.symm h)

private theorem two_distinct_member_order {A : Type*} {a b : A} {xs : List A}
    (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) :
    (∃ u v w, xs = u++a::(v++b::w)) ∨ (∃ u v w, xs = u++b::(v++a::w)) := by
  induction xs with
  | nil => simp at ha
  | cons t xs ih =>
    rcases List.mem_cons.mp ha with hAt | haTail
    · subst t
      have hb' := (List.mem_cons.mp hb).resolve_left (Ne.symm hne)
      obtain ⟨v,w,hw⟩ := List.append_of_mem hb'
      exact Or.inl ⟨[],v,w,by simp [hw]⟩
    · rcases List.mem_cons.mp hb with hBt | hbTail
      · subst t
        obtain ⟨v,w,hw⟩ := List.append_of_mem haTail
        exact Or.inr ⟨[],v,w,by simp [hw]⟩
      · rcases ih haTail hbTail with ⟨u,v,w,he⟩ | ⟨u,v,w,he⟩
        · exact Or.inl ⟨t::u,v,w,by simp [he]⟩
        · exact Or.inr ⟨t::u,v,w,by simp [he]⟩

theorem two_fresh_children_disjoint_ordered
    (hCanon : ∀ e ∈ g, e.1 < e.2) {seen : Finset ℕ}
    {u v w : List (Action C O)} {a b : C} {o p : O}
    (h : Chronology P seen (u++Action.invoke a o::(v++Action.invoke b p::w)))
    (hNew : (visit P b p).third ∉ advance P seen (u++Action.invoke a o::v)) :
    Disjoint (P.data (P.next o)).focus (P.data (P.next p)).focus := by
  have hOld := h.at_invoke P
  have hLate : Chronology P seen ((u++Action.invoke a o::v)++Action.invoke b p::w) := by
    simpa only [List.append_assoc,List.cons_append] using h
  have hNewData := hLate.at_invoke P
  have hCov := child_focus_known_after P hOld.1 hOld.2
  have hMon : insert (visit P a o).third (advance P seen u) ⊆
      advance P seen (u++Action.invoke a o::v) := by
    rw [advance_append,advance_cons,stepSeen_invoke]
    exact advance_extends P _ _
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact (fresh_child_not_known P hCanon hNewData.1 hNewData.2 hNew hf)
    ((hCov.mono hMon) e he)

/-- Given any safe prefix all of whose child entrances were fresh,
different live callers cannot own the same focus resource. Caller
sources are actual previous child entrances, except for distinct
prescribed roots. -/
theorem focus_caller_unique
    (hCanon : ∀ e ∈ g, e.1 < e.2) {seen : Finset ℕ} {xs : List (Action C O)}
    {roots : Set C} (h : Chronology P seen xs) (hFresh : AllFresh P seen xs)
    (hRoots : ∀ c ∈ roots, coversFocus seen (P.data c).focus)
    (hRootDis : ∀ c ∈ roots, ∀ d ∈ roots, c ≠ d →
      Disjoint (P.data c).focus (P.data d).focus)
    {c d : C} (hc : CallerSource P roots xs c) (hd : CallerSource P roots xs d)
    {e : Edge} (he : e ∈ (P.data c).focus) (hf : e ∈ (P.data d).focus) :
    c = d := by
  rcases hc with hc | ⟨a,o,ha,hec⟩ <;> rcases hd with hd | ⟨b,p,hb,hed⟩
  · by_contra hne
    exact Finset.disjoint_left.mp (hRootDis c hc d hd hne) he hf
  · subst d
    obtain ⟨early,late,hs⟩ := List.append_of_mem hb
    have hh := (hs ▸ h : Chronology P seen (early ++ Action.invoke b p :: late)).at_invoke P
    have hn := hFresh early late b p hs
    exact (fresh_child_not_known P hCanon hh.1 hh.2 hn hf
      ((hRoots c hc).mono (advance_extends P seen early) e he)).elim
  · subst c
    obtain ⟨early,late,hs⟩ := List.append_of_mem ha
    have hh := (hs ▸ h : Chronology P seen (early ++ Action.invoke a o :: late)).at_invoke P
    have hn := hFresh early late a o hs
    exact (fresh_child_not_known P hCanon hh.1 hh.2 hn he
      ((hRoots d hd).mono (advance_extends P seen early) e hf)).elim
  · subst c
    subst d
    by_contra hne
    have hab : Action.invoke a o ≠ Action.invoke b p := by
      intro h
      obtain ⟨_,rfl⟩ := Action.invoke.inj h
      exact hne rfl
    rcases two_distinct_member_order ha hb hab with ⟨u,v,w,hw⟩ | ⟨u,v,w,hw⟩
    · have hR := hFresh (u++Action.invoke a o::v) w b p
        (by simpa only [List.append_assoc,List.cons_append] using hw)
      exact Finset.disjoint_left.mp (two_fresh_children_disjoint_ordered P hCanon (hw ▸ h) hR) he hf
    · have hR := hFresh (u++Action.invoke b p::v) w a o
        (by simpa only [List.append_assoc,List.cons_append] using hw)
      exact Finset.disjoint_left.mp (two_fresh_children_disjoint_ordered P hCanon (hw ▸ h) hR) hf he

end JSP960.BookJointSurvival.Timeline
