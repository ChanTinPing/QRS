module

public import BookJointSurvivalFocusOwners
@[expose] public section

/-! The zero-extra branch has no genuine shared physical type outside
its own logical slot. The argument is by the first actual repeated
eager read, not an independence claim about a selected history. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual PhysicalInvocation

variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

def PhysicalReadInjective (xs : List (Action C O)) : Prop :=
  ∀ c o d p, Action.read c o ∈ xs → Action.read d p ∈ xs →
    P.kind o = P.kind p → (c,o) = (d,p)

theorem PhysicalReadInjective.mono {xs ys : List (Action C O)} (h : xs ⊆ ys)
    (hy : PhysicalReadInjective P ys) : PhysicalReadInjective P xs :=
  fun c o d p hx hy' => hy c o d p (h hx) (h hy')

theorem first_physical_conflict {xs : List (Action C O)} (h : ¬ PhysicalReadInjective P xs) :
    ∃ early late c o d p,
      xs = early++Action.read d p::late ∧ Action.read c o ∈ early ∧
      P.kind o = P.kind p ∧ (c,o) ≠ (d,p) ∧ PhysicalReadInjective P early := by
  classical
  induction xs using List.reverseRecOn with
  | nil =>
    exact (h (by simp [PhysicalReadInjective])).elim
  | append_singleton xs a ih =>
    by_cases hPre : PhysicalReadInjective P xs
    · unfold PhysicalReadInjective at h
      push Not at h
      obtain ⟨c,o,d,p,hc,hd,hSame,hNe⟩ := h
      rcases List.mem_append.mp hc with hc | hc <;> rcases List.mem_append.mp hd with hd | hd
      · exact (hNe (hPre c o d p hc hd hSame)).elim
      · have hE := (List.mem_singleton.mp hd).symm
        exact ⟨xs,[],c,o,d,p,by rw [hE],hc,hSame,hNe,hPre⟩
      · have hE := (List.mem_singleton.mp hc).symm
        exact ⟨xs,[],d,p,c,o,by rw [hE],hd,hSame.symm,Ne.symm hNe,hPre⟩
      · have he := Action.read.inj ((List.mem_singleton.mp hc).trans (List.mem_singleton.mp hd).symm)
        exact (hNe (Prod.ext he.1 he.2)).elim
    · obtain ⟨u,v,c,o,d,p,he,hm,hK,hN,hQ⟩ := ih hPre
      exact ⟨u,v++[a],c,o,d,p,by simp only [he,List.append_assoc,List.cons_append],
        hm,hK,hN,hQ⟩

/-- If all reads in a zero-extra prefix are physically unique, every
actual child entry in that prefix enrolls a new label. -/
theorem fresh_of_unique_reads
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} {roots : Set C}
    (h : Chronology P seen xs) (hc : Causal P.next (roots,∅) xs)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ c o, o ∈ P.catalog c → enabled seed (P.kind o) = true)
    (hZero : extraSnapshot P seed seen xs = ∅) (hNodup : xs.Nodup)
    (hQuiet : PhysicalReadInjective P xs) : AllFresh P seen xs := by
  intro a b c o he hOld
  rw [he] at h hc hZero hNodup hQuiet
  have hSub := extraSnapshot_monotone_append P hHost h hCanon hSeed
  have hEm : extraSnapshot P seed seen a = ∅ := by
    rw [hZero] at hSub
    exact Finset.subset_empty.mp hSub
  have hAddr : Action.invoke c o ∉ a :=
    fun hMem => (List.nodup_append.mp hNodup).2.2 _ hMem _
      List.mem_cons_self rfl
  obtain ⟨d,p,hRead,hRead',hne,hK⟩ := old_invoke_forces_repeat_before P hHost h hc hCanon hSeed
    hEm (hEnabled c o (h.at_invoke P).1) hAddr hOld
  exact hne (hQuiet d p c o (List.mem_append_left _ hRead') (List.mem_append_left _ hRead) hK)

/-- The entire raw shared-clock trace in the zero-extra branch reads no
type at two different slots. This theorem uses no bound on initial
geometric degree and no ODE or prefix probability input. -/
theorem zero_extra_physical_reads_unique
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} {roots : Set C}
    (h : Chronology P seen xs) (hc : Causal P.next (roots,∅) xs)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ c o, o ∈ P.catalog c → enabled seed (P.kind o) = true)
    (hCatalogInj : ∀ c o p, o ∈ P.catalog c → p ∈ P.catalog c → P.kind o = P.kind p → o = p)
    (hRoots : ∀ c ∈ roots, coversFocus seen (P.data c).focus)
    (hRootDis : ∀ c ∈ roots, ∀ d ∈ roots, c ≠ d → Disjoint (P.data c).focus (P.data d).focus)
    (hZero : extraSnapshot P seed seen xs = ∅) (hLogical : xs.Nodup) :
    PhysicalReadInjective P xs := by
  classical
  by_contra hBad
  obtain ⟨early,late,c,o,d,p,hX,hEarlier,hKind,hDistinct,hQuiet⟩ := first_physical_conflict P hBad
  rw [hX] at h hc hZero hLogical
  let hPre := h.prefix P
  have hSub := extraSnapshot_monotone_append P hHost h hCanon hSeed
  rw [hZero] at hSub
  have hEm := Finset.subset_empty.mp hSub
  have hFresh := fresh_of_unique_reads P hHost hPre hc.prefix hCanon hSeed hEnabled hEm
    (List.nodup_append.mp hLogical).1 hQuiet
  have hCanon' : ∀ e ∈ g, e.1 < e.2 := fun e he => hCanon e (List.mem_toFinset.mpr he)
  obtain ⟨u,v,he⟩ := List.append_of_mem hEarlier
  have hfEarlier : Chronology P seen (u++Action.read c o::v) := he ▸ hPre
  have hcEarlier : Causal P.next (roots,∅) (u++Action.read c o::v) := he ▸ hc.prefix
  have hCatO := (hfEarlier.at_read P).1
  have hCatP := (h.at_read P).1
  have hSrcC : CallerSource P roots early c := by
    rw [he]
    exact CallerSource.mono P (fun z hz => List.mem_append_left _ hz) hcEarlier.read_caller_source
  have hSrcD : CallerSource P roots early d := hc.read_caller_source
  obtain ⟨e,heFocus,heTri⟩ := (P.sound c o hCatO).2.2
  obtain ⟨f,hfFocus,hfTri⟩ := (P.sound d p hCatP).2.2
  have hne : e ≠ f := by
    rintro rfl
    have hCall := focus_caller_unique P hCanon' hPre hFresh hRoots hRootDis hSrcC hSrcD heFocus hfFocus
    subst d
    exact hDistinct (by rw [hCatalogInj c o p hCatO hCatP hKind])
  have hR : Chronology P seen ((u++Action.read c o::v)++Action.read d p::late) := he ▸ h
  have hMark := repeated_read_registered_extra P hHost hR hCanon hSeed hKind heFocus
    (mem_faceEdges.mpr heTri) hfFocus (mem_faceEdges.mpr hfTri) hne (hEnabled d p hCatP)
  have hB : (hPre.birthLog P hHost hCanon hSeed).asEnrollment.birthFace (P.kind p) := by
    rcases hMark with hB | ⟨g,_,hg⟩
    · exact he.symm ▸ hB
    · have hg' : g ∈ (hPre.birthLog P hHost hCanon hSeed).extra := he.symm ▸ hg
      rw [← hPre.extraSnapshot_eq P hHost hCanon hSeed,hEm] at hg'
      simp at hg'
  obtain ⟨w,hwV,hwKind⟩ := (hPre.invoked_legal P hHost).birthFace_of_invocation hCanon hSeed hB
  have hwMem := (firstIntroductions_sublist _ _).subset hwV
  obtain ⟨⟨a,b⟩,hab,hwE⟩ := List.mem_map.mp hwMem
  have hEnt := mem_invocations_iff.mp hab
  obtain ⟨ap,bp,hs⟩ := List.append_of_mem hEnt
  have hOwn := (hs ▸ hPre : Chronology P seen (ap++Action.invoke a b::bp)).at_invoke P
  have hNew := hFresh ap bp a b hs
  have hV := visit_spec P hOwn.1
  have hSame : P.kind b = P.kind p := hV.1.symm.trans ((congrArg PivotVisit.face hwE).trans hwKind)
  have hBornSrc : CallerSource P roots early (P.next b) := Or.inr ⟨a,b,hEnt,rfl⟩
  have hSpokes := fresh_child_is_two_spokes P hCanon' hOwn.1 hOwn.2 hNew
  have hNoSide (q : C) (s : O) (hd : CallerSource P roots early q)
      (hCat : s ∈ P.catalog q) (hEq : P.kind s = P.kind b) (x : Edge)
      (hx : x ∈ (P.data q).focus) :
      x ∉ (P.data (P.next b)).focus := by
    intro hh
    have hCaller := focus_caller_unique P hCanon' hPre hFresh hRoots hRootDis hd hBornSrc hx hh
    subst q
    exact born_child_omits_parent P hOwn.1 hCat hEq
  have hEs := faceEdges_eq_of_three (visit P a b).left_mem (visit P a b).right_mem
    (visit P a b).third_mem (visit P a b).pivot_ne ((visit P a b).third_ne false).symm
    ((visit P a b).third_ne true).symm
  rw [hV.1,edge_comm ((visit P a b).pivot false) (visit P a b).third,
    edge_comm ((visit P a b).pivot true) (visit P a b).third] at hEs
  have hPivot (q : C) (s : O) (hd : CallerSource P roots early q)
      (hCat : s ∈ P.catalog q) (hEq : P.kind s = P.kind b) (x : Edge)
      (hx : x ∈ (P.data q).focus) (hxTri : x ∈ faceEdges (P.kind s)) :
      x = edge ((visit P a b).pivot false) ((visit P a b).pivot true) := by
    have hNot := hNoSide q s hd hCat hEq x hx
    rw [hEq,hEs] at hxTri
    rw [hSpokes] at hNot
    simp only [Finset.mem_insert,Finset.mem_singleton] at hxTri hNot
    rcases hxTri with h | h | h
    · exact h
    · exact (hNot (Or.inl h)).elim
    · exact (hNot (Or.inr h)).elim
  exact hne ((hPivot c o hSrcC hCatO (hKind.trans hSame.symm) e heFocus
    (mem_faceEdges.mpr heTri)).trans
    (hPivot d p hSrcD hCatP hSame.symm f hfFocus (mem_faceEdges.mpr hfTri)).symm)

end JSP960.BookJointSurvival.Timeline
