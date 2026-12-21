module

public import BookJointSurvivalCappedSupport
@[expose] public section

/-! The marked ancestry may include selected overshoot endpoints in
addition to ordinary repaired contacts, while the underlying chronological
process remains unchanged. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual Timeline PhysicalInvocation InvocationProgram

theorem ResourceForest.retain_mono_marks {A : Type*} (T : ResourceForest A)
    {K M : Finset A} (h : K ⊆ M) : T.retain K ⊆ T.retain M := by
  classical
  intro x hx
  obtain ⟨hm,y,hy,hPath⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hm,y,h hy,hPath⟩

theorem BirthLog.repairMarks_in_larger_core {m : ℕ} (L : BirthLog m)
    (offers : Finset Offer) (marks : Finset Edge) (hSub : L.repairMarks offers ⊆ marks) :
    L.repairMarks offers ⊆ L.asResourceForest.retain marks :=
  (Timeline.BirthLog.marks_in_retained_core L offers).trans (L.asResourceForest.retain_mono_marks hSub)

namespace Timeline
variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

set_option maxHeartbeats 900000 in
theorem Chronology.native_pair_at_chain_link_extra_marks
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {full : List (Action C O)} {roots : Set C}
    (h : Chronology P seen full) (hc : Causal P.next (roots,∅) full)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers) (extraMarks : Finset Edge) :
    let L := h.birthLog P hHost hCanon hSeed
    let M := L.repairMarks offers ∪ extraMarks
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
    exact Or.inl (Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ hR)))
  obtain ⟨k,hSet⟩ := L.birthFace_index hB
  have hThree := L.birthFace_edges k hSet
  have hPFull : Action.invoke a p ∈ full := heq.symm ▸ List.mem_append_left _ hP
  have spokeEntered (r : Bool) (hp : L.bornEdge k r ∈ (P.data a).focus) :
      L.bornEdge k r ∈ U.retain M := by
    by_cases hOff : L.bornEdge k r ∈ U.retain M
    · exact hOff
    exfalso
    obtain ⟨W,hPar,hOwn⟩ := hOut.2 a p hPFull _ hp (L.bornEdge_ordinary k r)
      (L.bornEdge_not_seed k r) (fun he => hOff
        (U.retain_mono_marks (show L.repairMarks offers ⊆ M from Finset.subset_union_left) he))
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


section Time
variable {V : Type*} [LinearOrder V]
theorem native_pair_no_retained_other_child_marked {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    {root : C} {i j : Fin m} {b d : Bool} {A : Offer}
    (hFocus : (P.data root).focus = {L.bornEdge j false,L.bornEdge j true})
    (hStep : (L.asResourceForest.chainForest marks).step
      (L.bornEdge j d) (L.bornEdge i b))
    (hTw : j ∉ L.retainedTwins marks)
    (hTarget : L.ownsType (L.bornEdge i b) A)
    {Q : Offer} (hDiff : Q ≠ A)
    (k : Fin m) (hQ : faceVerts Q = L.birthVertices k)
    (hPivot : edge (L.parent k false) (L.parent k true) ∈ (P.data root).focus)
    (r : Bool) :
    L.bornEdge k r ∉ L.asResourceForest.retain marks := by
  classical
  let T := L.asResourceForest
  let M := marks
  let e := L.bornEdge i b
  let f := L.bornEdge j d
  let x := L.bornEdge k r
  let p := edge (L.parent k false) (L.parent k true)
  have hDep := (T.chainUp_iff M e f).mp hStep.2.2
  have hfRet := (T.mem_chainNodes_iff M f |>.mp hStep.1).1
  have heRet := (T.mem_chainNodes_iff M e |>.mp hStep.2.1).1
  intro hx
  have hpRet := T.retain_closed M x hx p (L.resourceParent_birth k r)
  have hOther := L.other_spoke_not_retained M hfRet hTw
  have hpEq : p = f := by
    change p ∈ (P.data root).focus at hPivot
    rw [hFocus] at hPivot
    simp only [Finset.mem_insert,Finset.mem_singleton] at hPivot
    cases d <;> rcases hPivot with h | h
    · exact h
    · exact (hOther (h ▸ hpRet)).elim
    · exact (hOther (h ▸ hpRet)).elim
    · exact h
  have hex : e = x := by
    by_contra hne
    exact hDep.2 (T.two_retained_children_cut M heRet hx hDep.1
      (hpEq ▸ L.resourceParent_birth k r) hne)
  have hOwn : L.ownsType e Q := ⟨k,r,hex,hQ⟩
  exact hDiff (L.ownsType_unique hOwn hTarget)

/-- The canonical native pair, at the selected successor's physical
priority, is forward-only and has no retained nonroot focus. -/
theorem native_pair_timed_forward_marked {m : ℕ} (L : BirthLog m) (offers : Finset Offer) (marks : Finset Edge)
    (hSub : L.repairMarks offers ⊆ marks)
    {root : C} {i j : Fin m} {b d : Bool} {A T₀ : Offer}
    (hFocus : (P.data root).focus = {L.bornEdge j false,L.bornEdge j true})
    (hParent : (P.data root).parent = some T₀)
    (hBirth : faceVerts T₀ = L.birthVertices j)
    (hStep : (L.asResourceForest.chainForest marks).step
      (L.bornEdge j d) (L.bornEdge i b))
    (hTw : j ∉ L.retainedTwins marks)
    (hTarget : L.ownsType (L.bornEdge i b) A)
    (prio : Offer → V) (fuel : ℕ) {seen : Finset ℕ}
    (hTran : Chronology P seen (timed (prio ∘ P.kind) P.catalog P.next fuel root (prio A)).1)
    (hAd : ∀ c o, Action.invoke c o ∈ (timed (prio ∘ P.kind) P.catalog P.next fuel root (prio A)).1 →
      P.kind o ∈ offers ∧ L.asEnrollment.admitted (P.kind o))
    (hOutside : ∀ c o, Action.invoke c o ∈ (timed (prio ∘ P.kind) P.catalog P.next fuel root (prio A)).1 →
      outsideCanonical P L (L.asResourceForest.retain marks) c) :
    let xs := (timed (prio ∘ P.kind) P.catalog P.next fuel root (prio A)).1
    let core := L.asResourceForest.retain marks
    ForwardEntering P L.asResourceForest xs ∧
    (∀ c o, Action.read c o ∈ xs → (c = root ∨ OutsideCaller P L core c)) ∧
    (∀ c o, Action.invoke c o ∈ xs →
      ∃ k : Fin m, faceVerts (P.kind o) = L.birthVertices k ∧
        edge (L.parent k false) (L.parent k true) ∈ (P.data c).focus ∧
        (P.data (P.next o)).focus = {L.bornEdge k false,L.bornEdge k true} ∧
        OutsideCaller P L core (P.next o)) := by
  intro xs core
  have hN : NativeFocus P L offers root := by
    intro e he
    have hDep := (L.asResourceForest.chainUp_iff _ _ _).mp hStep.2.2
    have hCore := L.repairMarks_in_larger_core offers marks hSub
    have hOther := L.other_spoke_not_retained marks
      ((L.asResourceForest.mem_chainNodes_iff _ _).mp hStep.1).1 hTw
    have hNot (r : Bool) : L.bornEdge j r ∉ L.repairMarks offers := by
      by_cases hR : r = d
      · subst r
        intro hIn
        apply hDep.2
        classical
        simp only [ResourceForest.cutpoints,Finset.mem_union]
        exact Or.inl (Or.inl (hSub hIn))
      · have hEq : r = !d := by cases r <;> cases d <;> simp at hR ⊢
        exact fun hm => hOther (hEq ▸ hCore hm)
    rw [hFocus] at he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨L.bornEdge_ordinary j false,hNot false,fun _ => ⟨T₀,hParent,j,false,rfl,hBirth⟩⟩
    · exact ⟨L.bornEdge_ordinary j true,hNot true,fun _ => ⟨T₀,hParent,j,true,rfl,hBirth⟩⟩
  refine retained_assay_forward P L offers core (L.repairMarks_in_larger_core offers marks hSub)
    (L.asResourceForest.retain_closed _) hTran
    (timed_causal _ _ _ _ _ _ ({root},∅) rfl) hN hAd hOutside ?_
  intro o ho k hQ hPivot r
  have hh : prio (P.kind o) < prio A := timed_invocation_below_top (prio ∘ P.kind) P.catalog P.next fuel root (prio A) ho
  have hDiff : P.kind o ≠ A := fun h => hh.ne (congrArg prio h)
  exact native_pair_no_retained_other_child_marked P L marks hFocus hStep hTw hTarget hDiff k hQ hPivot r

end Time

theorem native_pair_root_healthy_marked {m : ℕ} (L : BirthLog m) (offers : Finset Offer) (marks : Finset Edge)
    (hSub : L.repairMarks offers ⊆ marks)
    {root : C} {i j : Fin m} {b d : Bool} {T : Offer}
    (hF : (P.data root).focus = {L.bornEdge j false,L.bornEdge j true})
    (hP : (P.data root).parent = some T)
    (hB : faceVerts T = L.birthVertices j)
    (hStep : (L.asResourceForest.chainForest marks).step
      (L.bornEdge j d) (L.bornEdge i b))
    (hTw : j ∉ L.retainedTwins marks) :
    NativeFocus P L offers root := by
  intro e he
  have hDep := (L.asResourceForest.chainUp_iff _ _ _).mp hStep.2.2
  have hCore := L.repairMarks_in_larger_core offers marks hSub
  have hOther := L.other_spoke_not_retained marks
    ((L.asResourceForest.mem_chainNodes_iff _ _).mp hStep.1).1 hTw
  have hNot (r : Bool) : L.bornEdge j r ∉ L.repairMarks offers := by
    by_cases hR : r = d
    · subst r
      intro hIn
      apply hDep.2
      classical
      simp only [ResourceForest.cutpoints,Finset.mem_union]
      exact Or.inl (Or.inl (hSub hIn))
    · have hEq : r = !d := by cases r <;> cases d <;> simp at hR ⊢
      exact fun hm => hOther (hEq ▸ hCore hm)
  rw [hF] at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact ⟨L.bornEdge_ordinary j false,hNot false,fun _ => ⟨T,hP,j,false,rfl,hB⟩⟩
  · exact ⟨L.bornEdge_ordinary j true,hNot true,fun _ => ⟨T,hP,j,true,rfl,hB⟩⟩

noncomputable def AssayEvidence.native_pair_marked {m : ℕ} (L : BirthLog m) (offers : Finset Offer) (marks : Finset Edge)
    (hSub : L.repairMarks offers ⊆ marks)
    {root : C} {i j : Fin m} {b d : Bool} {A T₀ : Offer}
    (hF : (P.data root).focus = {L.bornEdge j false,L.bornEdge j true})
    (hP : (P.data root).parent = some T₀)
    (hB : faceVerts T₀ = L.birthVertices j)
    (hStep : (L.asResourceForest.chainForest marks).step
      (L.bornEdge j d) (L.bornEdge i b))
    (hTw : j ∉ L.retainedTwins marks)
    (hTarget : L.ownsType (L.bornEdge i b) A)
    (prio : Offer → ℝ) (fuel : ℕ) {seen : Finset ℕ} {full : List (Action C O)}
    (letCut : let xs := (timed (prio ∘ P.kind) P.catalog P.next fuel root (prio A)).1
      xs ⊆ full ∧ Chronology P seen xs ∧
        (∀ c o, Action.invoke c o ∈ xs →
          P.kind o ∈ offers ∧ L.asEnrollment.admitted (P.kind o)) ∧
        (∀ c o, Action.invoke c o ∈ xs →
          outsideCanonical P L (L.asResourceForest.retain marks) c) ∧
        (∀ c o, Action.read c o ∈ xs →
          outsideCanonical P L (L.asResourceForest.retain marks) c))
    (hCatalog : ∀ c o p, o ∈ P.catalog c → p ∈ P.catalog c → P.kind o = P.kind p → o = p) :
    AssayEvidence P L offers marks full := by
  let S := L.pairPortSpec marks i j b d hStep hTw
  let xs := (timed (prio ∘ P.kind) P.catalog P.next fuel root (prio A)).1
  have hNative := native_pair_root_healthy_marked P L offers marks hSub hF hP hB hStep hTw
  have hFwd := native_pair_timed_forward_marked P L offers marks hSub hF hP hB hStep hTw hTarget prio fuel
    letCut.2.1 letCut.2.2.1 letCut.2.2.2.1
  exact AssayEvidence.of_forward P offers S (root:=root) (xs:=xs) letCut.1 letCut.2.1
    (timed_causal _ _ _ _ _ _ ({root},∅) rfl) hF hNative (L.repairMarks_in_larger_core offers marks hSub)
    letCut.2.2.2.2 hFwd.1 hFwd.2.1 hFwd.2.2
    (fun o ho k hK f hCh r =>
      pair_port_choice_excluded i j b d hStep hTw hTarget
        (fun hh => (timed_invocation_below_top (prio ∘ P.kind) P.catalog P.next fuel root
          (prio A) ho).ne (congrArg prio hh)) k hK hCh r)
    (L.rank (L.label j)) (born_pair_rank_level P L j hF) hCatalog


end Timeline
end JSP960.BookJointSurvival
