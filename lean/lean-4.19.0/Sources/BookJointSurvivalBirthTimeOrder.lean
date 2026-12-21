module

public import BookJointSurvivalBirthPrefix
@[expose] public section

/-! Strict time order on the physical birth forest, cut only at direct
repair marks. Re-entering a pivot through an old birth inherits the
already established smaller clock of that earlier birth, rather than
creating a spurious reverse time direction. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual PhysicalInvocation

variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

omit [LinearOrder V] in
theorem Causal.invoke_caller_source {next : O → C} {roots : Set C}
    {xs ys : List (Action C O)} {c : C} {o : O}
    (h : Causal next (roots,∅) (xs++Action.invoke c o::ys)) :
    c ∈ roots ∨ ∃ d p, Action.invoke d p ∈ xs ∧ next p = c := by
  have hRead := h.invoke_has_read
  have hPre : Causal next (roots,∅) xs := h.prefix
  obtain ⟨u,v,he⟩ := List.append_of_mem hRead
  have hR := (he ▸ hPre : Causal next (roots,∅) (u++Action.read c o::v)).read_caller_source
  rcases hR with h | ⟨d,p,hm,hNext⟩
  · exact Or.inl h
  · exact Or.inr ⟨d,p,he.symm ▸ List.mem_append_left _ hm,hNext⟩

omit [LinearOrder V] in
theorem Chronology.full_birth_before_at
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {full xs ys : List (Action C O)}
    (h : Chronology P seen full) (hsplit : full = xs++ys)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (i : Fin (firstIntroductions seen (timelineVisits P full)).length) :
    let L := h.birthLog P hHost hCanon hSeed
    L.label i ∈ advance P seen xs →
    ∃ early late a b, xs = early++Action.invoke a b::late ∧
      (visit P a b).third = L.label i ∧ (visit P a b).pivot = L.parent i ∧
      (visit P a b).third ∉ advance P seen early := by
  subst full
  exact full_birth_from_earlier_prefix P hHost h hCanon hSeed i

/-- An actual candidate below a caller using an unmarked, born ordinary
resource has clock below that resource's original physical birth. The
same-clock bound holds even for an old candidate and with unrelated
positive defects elsewhere in the completed timeline. -/
theorem Chronology.invocation_below_unmarked_birth
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {full : List (Action C O)} {roots : Set C}
    (h : Chronology P seen full) (hc : Causal P.next (roots,∅) full)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (prio : Offer → V) (rootTime : V)
    (hClock : ∀ c o, Action.invoke c o ∈ full → prio (P.kind o) < actualCut P prio rootTime c) :
    let L := h.birthLog P hHost hCanon hSeed
    ∀ early late c o, full = early++Action.invoke c o::late →
    ∀ e ∈ (P.data c).focus, e ∉ L.repairMarks offers →
      ∀ T, L.ownsType e T → prio (P.kind o) < prio T := by
  intro L
  suffices go : ∀ k (early : List (Action C O)), early.length = k →
      ∀ late c o, full = early++Action.invoke c o::late →
      ∀ e ∈ (P.data c).focus, e ∉ L.repairMarks offers →
        ∀ T, L.ownsType e T → prio (P.kind o) < prio T by
    intro early
    exact go early.length early rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro early hk late c o hx e he hUn T hOwn
    have heOrd : e ∈ L.ordinary := by
      obtain ⟨i,b,rfl,_⟩ := hOwn
      exact L.bornEdge_ordinary i b
    have heSeed : e ∉ seed := by
      obtain ⟨i,b,rfl,_⟩ := hOwn
      exact L.bornEdge_not_seed i b
    have hAt := (hx ▸ h : Chronology P seen (early++Action.invoke c o::late))
    have hcAt := (hx ▸ hc : Causal P.next (roots,∅) (early++Action.invoke c o::late))
    have hP : prio (P.kind o) < actualCut P prio rootTime c :=
      hClock c o (hx.symm ▸ List.mem_append_right _ List.mem_cons_self)
    rcases hcAt.invoke_caller_source with hRoot | ⟨d,p,hPrev,hNext⟩
    · exact (heSeed (hRoots c hRoot he)).elim
    subst c
    have hSource := hAt.prefix P
    have hV := hSource.invoked_face_known P hPrev
    have hM := (P.sound d p hV.1).1
    rw [actualCut_next P prio rootTime hV.1] at hP
    have heFace : e ∈ faceEdges (P.kind p) := by
      rw [P.childFocus d p hV.1] at he
      exact (Finset.mem_sdiff.mp he).1
    have hEn : L.enrolled = advance P seen full := h.birthLog_enrolled P hHost hCanon hSeed
    have hExtend : advance P seen early ⊆ L.enrolled := by
      rw [hEn,hx,advance_append]
      exact advance_extends P _ _
    have hAdmission : L.asEnrollment.admitted (P.kind p) := ⟨L.known_face_registered _
      (hHost _ hM) (hV.2.trans hExtend),hEnabled _ hM⟩
    have hB : L.asEnrollment.birthFace (P.kind p) := by
      by_contra hNot
      exact hUn (Finset.mem_union_left _ (exceptional_ordinary_contact_marked
        (hOffer _ hM) hAdmission hNot heFace heOrd))
    obtain ⟨i,hi⟩ := L.birthFace_index hB
    rw [L.birthFace_edges i hi] at heFace
    simp only [Finset.mem_insert,Finset.mem_singleton] at heFace
    rcases heFace with hPivot | hS | hS
    · have hzFace : L.label i ∈ faceVerts (P.kind p) := by
        rw [hi]
        simp
      obtain ⟨u,v,a,b,ha,hLabel,hPivot',_⟩ :=
        h.full_birth_before_at P hHost hx hCanon hSeed i (hV.2 hzFace)
      have hU : u.length < k := by
        have hh := congrArg List.length ha
        simp only [List.length_append,List.length_cons,hk] at hh
        omega
      have hSplit : full = u++Action.invoke a b::(v++Action.invoke (P.next p) o::late) := by
        rw [hx,ha]
        simp only [List.append_assoc,List.cons_append]
      have hca := (hSplit ▸ h :
        Chronology P seen (u++Action.invoke a b::(v++Action.invoke (P.next p) o::late))).at_invoke P
      have hInfo := visit_spec P hca.1
      have hF : e ∈ (P.data a).focus := by
        have hPvt : ((visit P a b).pivot false,(visit P a b).pivot true) ∈ (P.data a).focus := hInfo.2
        have hCan := hCanon _ (List.mem_toFinset.mpr (P.focusInHost _ _ hPvt))
        change (visit P a b).pivot false < (visit P a b).pivot true at hCan
        rw [hPivot,← hPivot',edge_of_le hCan.le]
        exact hPvt
      have hEq : P.kind b = P.kind p := by
        apply offer_eq_of_verts_eq
        rw [← hInfo.1,(visit P a b).verts,hLabel,hPivot',hi]
      have hs := ih u.length hU u rfl _ a b hSplit e hF hUn T hOwn
      rw [hEq] at hs
      exact hP.trans hs
    · rwa [L.ownsType_unique hOwn ⟨i,false,hS,hi⟩]
    · rwa [L.ownsType_unique hOwn ⟨i,true,hS,hi⟩]

end JSP960.BookJointSurvival.Timeline
