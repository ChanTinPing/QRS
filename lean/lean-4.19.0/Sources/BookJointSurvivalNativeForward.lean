module

public import BookJointSurvivalForwardAssay
@[expose] public section

/-! Discharge the sole retained-spine exclusion for an actual native
pair with its genuine earlier cutoff. Also discharge forward movement,
outside support, and the two-root physical clock identity pointwise. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open Timeline InvocationProgram

theorem BirthLog.resourceRank_born {m : ℕ} (L : BirthLog m) (i : Fin m) (b : Bool) :
    L.resourceRank (L.bornEdge i b) = L.rank (L.label i) := by
  unfold BirthLog.bornEdge
  rw [L.resourceRank_edge,max_eq_left (L.older i b).le]

namespace Timeline

variable {O C : Type*} {g : Graph} {os : List Offer}

theorem Chronology.suffix {P : Presentation O C g os} {seen : Finset ℕ}
    {xs ys : List (Action C O)} (h : Chronology P seen (xs++ys)) :
    Chronology P (advance P seen xs) ys := by
  induction xs generalizing seen with
  | nil => exact h
  | cons a xs ih =>
    cases h with
    | next _ _ _ ht => exact ih ht

variable {V : Type*} [LinearOrder V]

theorem timed_invocation_below_top (get : O → V) (catalog : C → List O) (next : O → C)
    (fuel : ℕ) (c : C) (t : V) {d : C} {o : O}
    (h : Action.invoke d o ∈ (timed get catalog next fuel c t).1) : get o < t := by
  induction fuel generalizing c t with
  | zero => simp [timed] at h
  | succ j ih =>
    let ord := ordered get (catalog c)
    let rc := fun o v => timed get catalog next j (next o) v
    have hN : Action.invoke d o ∈ (timedBatch rc c t ord).1 := by
      change Action.invoke d o ∈ (catalog c).map (Action.read c) ++ (timedBatch rc c t ord).1 at h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨z,_,he⟩ := List.mem_map.mp h
        cases he
      · exact h
    rcases invocation_in_timedBatch rc c t ord hN with ⟨_,s,hs,ht⟩ | ⟨p,_,ht,hm,_,_,_⟩
    · have hP : ord.Perm ((catalog c).map fun o => (o,get o)) := List.mergeSort_perm _ _
      obtain ⟨y,_,h⟩ := List.mem_map.mp (hP.mem_iff.mp hs)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ht
    · exact (ih (next p.1) p.2 hm).trans ht

variable (P : Presentation O C g os)

theorem native_pair_no_retained_other_child {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    {root : C} {i j : Fin m} {b d : Bool} {A : Offer}
    (hFocus : (P.data root).focus = {L.bornEdge j false,L.bornEdge j true})
    (hStep : (L.asResourceForest.chainForest (L.repairMarks offers)).step
      (L.bornEdge j d) (L.bornEdge i b))
    (hTw : j ∉ L.retainedTwins (L.repairMarks offers))
    (hTarget : L.ownsType (L.bornEdge i b) A)
    {Q : Offer} (hDiff : Q ≠ A)
    (k : Fin m) (hQ : faceVerts Q = L.birthVertices k)
    (hPivot : edge (L.parent k false) (L.parent k true) ∈ (P.data root).focus)
    (r : Bool) :
    L.bornEdge k r ∉ L.asResourceForest.retain (L.repairMarks offers) := by
  classical
  let T := L.asResourceForest
  let M := L.repairMarks offers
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
theorem native_pair_timed_forward {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    {root : C} {i j : Fin m} {b d : Bool} {A T₀ : Offer}
    (hFocus : (P.data root).focus = {L.bornEdge j false,L.bornEdge j true})
    (hParent : (P.data root).parent = some T₀)
    (hBirth : faceVerts T₀ = L.birthVertices j)
    (hStep : (L.asResourceForest.chainForest (L.repairMarks offers)).step
      (L.bornEdge j d) (L.bornEdge i b))
    (hTw : j ∉ L.retainedTwins (L.repairMarks offers))
    (hTarget : L.ownsType (L.bornEdge i b) A)
    (prio : Offer → V) (fuel : ℕ) {seen : Finset ℕ}
    (hTran : Chronology P seen (timed (prio ∘ P.kind) P.catalog P.next fuel root (prio A)).1)
    (hAd : ∀ c o, Action.invoke c o ∈ (timed (prio ∘ P.kind) P.catalog P.next fuel root (prio A)).1 →
      P.kind o ∈ offers ∧ L.asEnrollment.admitted (P.kind o))
    (hOutside : ∀ c o, Action.invoke c o ∈ (timed (prio ∘ P.kind) P.catalog P.next fuel root (prio A)).1 →
      outsideCanonical P L (L.asResourceForest.retain (L.repairMarks offers)) c) :
    let xs := (timed (prio ∘ P.kind) P.catalog P.next fuel root (prio A)).1
    let core := L.asResourceForest.retain (L.repairMarks offers)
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
    have hCore := BirthLog.marks_in_retained_core L offers
    have hOther := L.other_spoke_not_retained (L.repairMarks offers)
      ((L.asResourceForest.mem_chainNodes_iff _ _).mp hStep.1).1 hTw
    have hNot (r : Bool) : L.bornEdge j r ∉ L.repairMarks offers := by
      by_cases hR : r = d
      · subst r
        intro hIn
        apply hDep.2
        classical
        simp only [ResourceForest.cutpoints,Finset.mem_union]
        exact Or.inl (Or.inl hIn)
      · have hEq : r = !d := by cases r <;> cases d <;> simp at hR ⊢
        exact fun hm => hOther (hEq ▸ hCore hm)
    rw [hFocus] at he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨L.bornEdge_ordinary j false,hNot false,fun _ => ⟨T₀,hParent,j,false,rfl,hBirth⟩⟩
    · exact ⟨L.bornEdge_ordinary j true,hNot true,fun _ => ⟨T₀,hParent,j,true,rfl,hBirth⟩⟩
  refine retained_assay_forward P L offers core (BirthLog.marks_in_retained_core L offers)
    (L.asResourceForest.retain_closed _) hTran
    (timed_causal _ _ _ _ _ _ ({root},∅) rfl) hN hAd hOutside ?_
  intro o ho k hQ hPivot r
  have hh : prio (P.kind o) < prio A := timed_invocation_below_top (prio ∘ P.kind) P.catalog P.next fuel root (prio A) ho
  have hDiff : P.kind o ≠ A := fun h => hh.ne (congrArg prio h)
  exact native_pair_no_retained_other_child P L offers hFocus hStep hTw hTarget hDiff k hQ hPivot r

end Timeline
end JSP960.BookJointSurvival
