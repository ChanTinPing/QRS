module

public import TrueFourCycleNativePrefixLane
@[expose] public section

/-! Fully witnessed stage intervals in a stopped actual open-cone
prefix. The ordinal endpoint is measured by the exact number of
named-core invocations from that particular initial caller, not by the
number of eligible or eagerly exposed named triangles. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer} {L : ℕ}

def recordedConeRoute (P : Presentation O C g os) (τ : Fin L→Offer)
    (xs : List (Action C O)) : C→List (Fin L×O)→C→Prop
  | c,[],d => c=d
  | c,(i,o)::ls,d => Action.invoke c o∈xs ∧ P.kind o=τ i ∧
      recordedConeRoute P τ xs (P.next o) ls d

theorem recordedConeRoute.snoc
    {P : Presentation O C g os} {τ : Fin L→Offer}
    {xs : List (Action C O)} {c d : C} {ls : List (Fin L×O)}
    (h : recordedConeRoute P τ xs c ls d)
    {i : Fin L} {o : O} (hi : Action.invoke d o∈xs) (hk : P.kind o=τ i) :
    recordedConeRoute P τ xs c (ls++[(i,o)]) (P.next o) := by
  induction ls generalizing c with
  | nil =>
    change c=d at h
    subst d
    exact ⟨hi,hk,rfl⟩
  | cons x xs ih =>
    obtain ⟨i',o'⟩ := x
    obtain ⟨h₁,h₂,h₃⟩ := h
    exact ⟨h₁,h₂,ih h₃⟩

theorem recordedConeRoute.actual
    {P : Presentation O C g os} {τ : Fin L→Offer}
    {xs : List (Action C O)} {seen : Finset ℕ} (hCh : Chronology P seen xs)
    {c d : C} {ls : List (Fin L×O)} (h : recordedConeRoute P τ xs c ls d) :
    actualConeGateRoute P τ c ls := by
  induction ls generalizing c with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨i,o⟩ := x
    obtain ⟨h₁,h₂,h₃⟩ := h
    exact ⟨(hCh.invoked_face_known P h₁).1,h₂,ih h₃⟩

theorem recordedConeRoute.finish_parent
    {P : Presentation O C g os} {τ : Fin L→Offer}
    {xs : List (Action C O)} {seen : Finset ℕ} (hCh : Chronology P seen xs)
    {c d : C} {ls : List (Fin L×O)} (h : recordedConeRoute P τ xs c ls d)
    (i : Fin L) (hPar : (P.data c).parent=some (τ i)) :
    (P.data d).parent=some (τ ((i::ls.map Prod.fst).getLast (by simp))) := by
  induction ls generalizing c i with
  | nil =>
    change c=d at h
    subst d
    simpa using hPar
  | cons x ls ih =>
    obtain ⟨j,o⟩ := x
    obtain ⟨h₁,h₂,h₃⟩ := h
    have hj := ih h₃ j ((P.childParent _ _ (hCh.invoked_face_known P h₁).1).trans (congrArg some h₂))
    simpa only [List.map_cons,List.getLast_cons_cons] using hj

theorem NamedPrefixReach.extract_recorded_route
    {P : Presentation O C g os} {τ : Fin L→Offer}
    {xs : List (Action C O)} {seen : Finset ℕ} {S : Finset Edge}
    {roots : Set C} (hCh : Chronology P seen xs)
    (hNamed : ∀ T∈os,faceEdges T⊆S → ∃ j,τ j=T)
    {c : C} (hr : NamedPrefixReach P S roots xs c) :
    ∃ d∈roots,∃ ls,recordedConeRoute P τ xs d ls c := by
  induction hr with
  | @root c hc => exact ⟨c,hc,[],rfl⟩
  | @next c o _ hi hn ih =>
    obtain ⟨d,hd,ls,hLs⟩ := ih
    obtain ⟨i,hI⟩ := hNamed _ (P.sound c o (hCh.invoked_face_known P hi).1).1 hn
    exact ⟨d,hd,ls++[(i,o)],hLs.snoc hi hI.symm⟩

theorem actual_named_prefix_reports_complete_stage_interval
    (P : Presentation O C g os) (dir : Bool) (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (hv : ∀ i,v≠vs i) (τ : Fin L→Offer)
    (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} {roots : Set C}
    (hCh : Chronology P seen xs) (hNamed : ∀ T∈os,faceEdges T⊆seed → ∃ j,τ j=T)
    (hInit : ∀ c∈roots,∃ i,(P.data c).parent=some (τ i) ∧
      (P.data c).focus⊆{coneSpoke v vs (if dir then i.succ else i.castSucc),coneRim vs i})
    {c : C} (hr : NamedPrefixReach P seed roots xs c) :
    ∃ d∈roots, ∃ (i j : Fin L) (ls : List (Fin L×O)), recordedConeRoute P τ xs d ls c ∧
      (P.data d).parent=some (τ i) ∧ (P.data c).parent=some (τ j) ∧
      (if dir then j.val=i.val+ls.length else i.val=j.val+ls.length) ∧
      (∀ k (hk : k<ls.length),
        if dir then (ls[k]).1.val=i.val+k+1 else (ls[k]).1.val+k+1=i.val) := by
  obtain ⟨d,hd,ls,hLs⟩ := hr.extract_recorded_route hCh hNamed
  obtain ⟨i,hPar,hF⟩ := hInit d hd
  let j := (i::ls.map Prod.fst).getLast (by simp)
  refine ⟨d,hd,i,j,ls,hLs,hPar,hLs.finish_parent hCh i hPar,?_⟩
  have hAct := hLs.actual hCh
  have extend (dir : Bool) (hIdx : ∀ k (hk : k<ls.length),
      if dir then (ls[k]).1.val=i.val+k+1 else (ls[k]).1.val+k+1=i.val) :
      (if dir then j.val=i.val+ls.length else i.val=j.val+ls.length) := by
    cases ls with
    | nil => cases dir <;> simp [j]
    | cons u us =>
      have hPos : (u::us).length>0 := by simp
      have hIdx' := hIdx ((u::us).length-1) (by omega)
      have hLast : j=((u::us)[(u::us).length-1]'(by omega)).1 := by
        change (i::(u::us).map Prod.fst).getLast (by simp)=_
        simp only [List.map_cons,List.getLast_cons_cons]
        change ((u::us).map Prod.fst).getLast (by simp)=_
        rw [List.getLast_eq_getElem]
        simp only [List.getElem_map,List.length_map]
      rw [hLast]
      cases dir <;> simp only [Bool.false_eq_true,↓reduceIte] at hIdx' ⊢ <;> omega
  cases dir
  · have h := actual_cone_gate_route_backward P v vs hv τ hτ d i ls hPar hF hAct
    have hIdx (k : ℕ) (hk : k<ls.length) : (ls[k]).1.val+k+1=i.val := by
      have hI := descending_cone_route_index i (ls.map Prod.fst) h k (by simpa using hk)
      rw [List.getElem_map] at hI
      exact hI
    exact ⟨extend false hIdx,hIdx⟩
  · have h := actual_cone_gate_route_forward P v vs hv τ hτ d i ls hPar hF hAct
    have hIdx (k : ℕ) (hk : k<ls.length) : (ls[k]).1.val=i.val+k+1 := by
      have hI := ascending_cone_route_index i (ls.map Prod.fst) h k (by simpa using hk)
      rw [List.getElem_map] at hI
      exact hI
    exact ⟨extend true hIdx,hIdx⟩

end
end JSP960.TrueFourCycle

