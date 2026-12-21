module

public import BookJointSurvivalActualChainClock
@[expose] public section

/-! The paired scans attached to interior retained births are native.
The nonnative cases are cutpoints or retained-twin charges, not
arbitrary additional losses at every physical chain link. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual Timeline PhysicalInvocation

theorem ResourceForest.two_retained_children_cut {A : Type*} (T : ResourceForest A)
    (marks : Finset A) {p x y : A}
    (hx : x ∈ T.retain marks) (hy : y ∈ T.retain marks)
    (hpx : T.parent x = some p) (hpy : T.parent y = some p) (hne : x ≠ y) :
    p ∈ T.cutpoints marks := by
  classical
  have hp := T.retain_closed marks x hx p hpx
  have hX : x ∈ children (T.retain marks) T.parent p := by simp [children,hx,hpx]
  have hY : y ∈ children (T.retain marks) T.parent p := by simp [children,hy,hpy]
  have h := Finset.one_lt_card.mpr ⟨x,hX,y,hY,hne⟩
  simp only [ResourceForest.cutpoints,Finset.mem_union,branches,Finset.mem_filter]
  exact Or.inr ⟨hp,h⟩

theorem BirthLog.other_spoke_not_retained {m : ℕ} (L : BirthLog m)
    (marks : Finset Edge) {i : Fin m} {b : Bool}
    (h : L.bornEdge i b ∈ L.asResourceForest.retain marks)
    (ht : i ∉ L.retainedTwins marks) :
    L.bornEdge i (!b) ∉ L.asResourceForest.retain marks := by
  intro ho
  apply ht
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  cases b
  · exact ⟨h,ho⟩
  · exact ⟨ho,h⟩

namespace Timeline
variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

set_option maxHeartbeats 900000 in
theorem Chronology.native_pair_at_chain_link
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {full : List (Action C O)} {roots : Set C}
    (h : Chronology P seen full) (hc : Causal P.next (roots,∅) full)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers) :
    let L := h.birthLog P hHost hCanon hSeed
    let M := L.repairMarks offers
    let U := L.asResourceForest
    let F := U.chainForest M
    ∀ (i j : Fin (firstIntroductions seen (timelineVisits P full)).length) (b d : Bool),
      F.step (L.bornEdge j d) (L.bornEdge i b) → j ∉ L.retainedTwins M →
      ∃ early late caller o,
        full = early++Action.invoke caller o::late ∧
        (visit P caller o).third = L.label i ∧
        (visit P caller o).third ∉ advance P seen early ∧
        (P.data caller).focus = {L.bornEdge j false,L.bornEdge j true} ∧
        ∃ T, (P.data caller).parent = some T ∧ faceVerts T = L.birthVertices j := by
  classical
  intro L M U F i j b d hStep hNoTwin
  let f := L.bornEdge j d
  let e := L.bornEdge i b
  have hDep := (U.chainUp_iff M e f).mp hStep.2.2
  have hRetF : f ∈ U.retain M := (U.mem_chainNodes_iff M f |>.mp hStep.1).1
  have hRetE : e ∈ U.retain M := (U.mem_chainNodes_iff M e |>.mp hStep.2.1).1
  have hfPiv : edge (L.parent i false) (L.parent i true) = f :=
    Option.some.inj ((L.resourceParent_birth i b).symm.trans hDep.1)
  let v := (firstIntroductions seen (timelineVisits P full)).get i
  have hv : v ∈ firstIntroductions seen (timelineVisits P full) := List.get_mem _ _
  obtain ⟨early,late,c,o,heq,hVisit,hFresh⟩ := firstIntro_actual_birth P hv
  have hLab : (visit P c o).third = L.label i := congrArg PivotVisit.third hVisit.symm
  have hCoord : (visit P c o).pivot = L.parent i := congrArg PivotVisit.pivot hVisit.symm
  have hFresh' : L.label i ∉ advance P seen early := by
    rw [← hLab, ← hVisit]
    exact hFresh
  have hCall := (heq ▸ h : Chronology P seen (early++Action.invoke c o::late))
  have hcCall := (heq ▸ hc : Causal P.next (roots,∅) (early++Action.invoke c o::late))
  have hSpec := visit_spec P (hCall.at_invoke P).1
  have hFoc : f ∈ (P.data c).focus := by
    have hC := hCanon _ (List.mem_toFinset.mpr (P.focusInHost _ _ hSpec.2))
    change (visit P c o).pivot false < (visit P c o).pivot true at hC
    rw [← hfPiv,← hCoord,edge_of_le hC.le]
    exact hSpec.2
  have hOut := h.actual_outside_parent_orientation P hHost hc hCanon hSeed hEnabled hRoots offers hOffer
  rcases hcCall.invoke_caller_source with hR | ⟨a,p,hP,hNext⟩
  · exact (L.bornEdge_not_seed j d (hRoots c hR hFoc)).elim
  subst c
  have hPrev := (hCall.prefix P).invoked_face_known P hP
  have hM := (P.sound a p hPrev.1).1
  have hE₀ := h.birthLog_enrolled P hHost hCanon hSeed
  have hExt : advance P seen early ⊆ L.enrolled := by
    rw [hE₀,heq,advance_append]
    exact advance_extends P _ _
  have hAd : L.asEnrollment.admitted (P.kind p) :=
    ⟨L.known_face_registered _ (hHost _ hM) (hPrev.2.trans hExt),hEnabled _ hM⟩
  have hFocus := P.childFocus a p hPrev.1
  have hFN : f ∈ faceEdges (P.kind p) ∧ f ∉ (P.data a).focus := by
    rw [hFocus] at hFoc
    exact Finset.mem_sdiff.mp hFoc
  have hB : L.asEnrollment.birthFace (P.kind p) := by
    by_cases hNot : L.asEnrollment.birthFace (P.kind p)
    · exact hNot
    exfalso
    apply hDep.2
    have hR := exceptional_ordinary_contact_marked (hOffer _ hM) hAd hNot hFN.1
      (L.bornEdge_ordinary j d)
    simp only [ResourceForest.cutpoints,Finset.mem_union]
    exact Or.inl (Or.inl (Finset.mem_union_left _ hR))
  obtain ⟨k,hSet⟩ := L.birthFace_index hB
  have hThree := L.birthFace_edges k hSet
  have hPFull : Action.invoke a p ∈ full := heq.symm ▸ List.mem_append_left _ hP
  have spokeEntered (r : Bool) (hp : L.bornEdge k r ∈ (P.data a).focus) :
      L.bornEdge k r ∈ U.retain M := by
    by_cases hOff : L.bornEdge k r ∈ U.retain M
    · exact hOff
    exfalso
    obtain ⟨W,hPar,hOwn⟩ := hOut.2 a p hPFull _ hp (L.bornEdge_ordinary k r)
      (L.bornEdge_not_seed k r) hOff
    have hEq := L.ownsType_unique hOwn ⟨k,r,rfl,hSet⟩
    exact (P.sound a p hPrev.1).2.1 (hEq ▸ hPar.symm)
  obtain ⟨x,hX,hXT⟩ := (P.sound a p hPrev.1).2.2
  have hxCases : x = edge (L.parent k false) (L.parent k true) ∨
      x = L.bornEdge k false ∨ x = L.bornEdge k true := by
    have hx := mem_faceEdges.mpr hXT
    simpa only [hThree,Finset.mem_insert,Finset.mem_singleton] using hx
  have hfCases : f = edge (L.parent k false) (L.parent k true) ∨
      f = L.bornEdge k false ∨ f = L.bornEdge k true := by
    simpa only [hThree,Finset.mem_insert,Finset.mem_singleton] using hFN.1
  have notPivot : f ≠ edge (L.parent k false) (L.parent k true) := by
    intro hf
    have hD (r : Bool) (hxE : x = L.bornEdge k r) : False := by
      have hXRet := spokeEntered r (hxE ▸ hX)
      have hz : L.label k ∈ faceVerts (P.kind p) := by rw [hSet]; simp
      have hOld := hPrev.2 hz
      have hNe : e ≠ L.bornEdge k r := by
        intro hEq
        have hh : (i,b) = (k,r) := L.birth_code_injective hEq
        have hj : i = k := congrArg Prod.fst hh
        exact hFresh' (hj.symm ▸ hOld) 
      exact hDep.2 (U.two_retained_children_cut M hRetE hXRet hDep.1
        (hf.symm ▸ L.resourceParent_birth k r) hNe)
    rcases hxCases with h | h | h
    · exact hFN.2 ((h.trans hf.symm) ▸ hX)
    · exact hD false h
    · exact hD true h
  have hjk : j = k := by
    rcases hfCases with h | h | h
    · exact (notPivot h).elim
    · exact congrArg Prod.fst (show (j,d) = (k,false) from L.birth_code_injective h)
    · exact congrArg Prod.fst (show (j,d) = (k,true) from L.birth_code_injective h)
  subst k
  have hOutside := L.other_spoke_not_retained M hRetF hNoTwin
  have hNoSource (b' : Bool) : L.bornEdge j b' ∉ (P.data a).focus := by
    intro hh
    by_cases hEq : d = b'
    · subst b'
      exact hFN.2 hh
    · have hB' : b' = !d := by cases b' <;> cases d <;> simp at hEq ⊢
      exact hOutside (hB' ▸ spokeEntered b' hh)
  have hPivotSource : edge (L.parent j false) (L.parent j true) ∈ (P.data a).focus := by
    rcases hxCases with h | h | h
    · exact h ▸ hX
    · exact (hNoSource false (h ▸ hX)).elim
    · exact (hNoSource true (h ▸ hX)).elim
  refine ⟨early,late,P.next p,o,heq,hLab,by rw [hLab]; exact hFresh',?_,
    P.kind p,P.childParent a p hPrev.1,hSet⟩
  rw [hFocus]
  change faceEdges (P.kind p) \ _ = _
  rw [hThree]
  ext z
  simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | h | h,hn⟩
    · exact (hn hPivotSource).elim
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl),hNoSource false⟩
    · exact ⟨Or.inr (Or.inr rfl),hNoSource true⟩

end Timeline
end JSP960.BookJointSurvival
