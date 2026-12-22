module

public import TrueFourCycleForwardNativeWordEvent
public import TrueFourCycleNonincidentRecordedPack
public import TrueFourCycleNonincidentOldPartition
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem forward_head_all_left_previous (p : Offer×Offer) (A : List Offer)
    (i : Fin (A.map (Prod.mk ForwardArm.left)).length) :
    forwardWordHead p (A.map (Prod.mk ForwardArm.left)) i =
      (p.1::A).get ⟨i.val,by simpa [List.length_map] using Nat.lt_succ_of_lt i.isLt⟩ := by
  induction A generalizing p with
  | nil => exact Fin.elim0 i
  | cons a A ih =>
      refine Fin.cases ?_ (fun j=>?_ ) i
      · simp [forwardWordHead,ForwardArm.parent]
      · have hh := ih (a,p.2) j
        simpa [forwardWordHead,ForwardArm.parent,ForwardArm.update,forwardUpdatePair,
          List.take_succ_cons,List.foldl_cons] using hh

def nativeNonincidentVisits {d B : ℕ} {g : Graph} {os : List Offer}
    {label : Fin d≃OfferType os} {i : Fin d} {w : List (ForwardArm×Offer)}
    (W : NativeForwardWord os label i w)
    (hinit : ∀ T∈os,Eligible g T) : List PivotVisit :=
  let P := actualPresentation Unit g os B hinit
  List.ofFn fun j=>visit P (W.caller B hinit j) (W.caller B hinit j,W.key j)

theorem actual_all_left_native_word_is_recorded
    {d B : ℕ} {g : Graph} {os : List Offer}
    {label : Fin d≃OfferType os} {i : Fin d} (A : List Offer)
    (W : NativeForwardWord os label i (A.map (Prod.mk .left)))
    (hinit : ∀ T∈os,Eligible g T)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) :
    let V := nativeNonincidentVisits (B:=B) W hinit
    (V.map PivotVisit.face=A) ∧ NonincidentRecordedWord (label i).val V := by
  intro V
  let P := actualPresentation Unit g os B hinit
  let w := A.map (Prod.mk ForwardArm.left)
  let z := (label i).val
  have hV (j : Fin w.length) :
      (visit P (W.caller B hinit j) (W.caller B hinit j,W.key j)).face=(w.get j).2 := by
    have h := forwardDecodedCaller_eligible B hinit z W.inPool W.noRepeated j
    exact (visit_spec P h).1
  have hFaces : V.map PivotVisit.face=A := by
    apply List.ext_getElem (by simp [V,nativeNonincidentVisits])
    intro j hj ha
    simp only [List.getElem_map]
    have hh := hV ⟨j,by simpa [w] using ha⟩
    simpa [V,nativeNonincidentVisits,w,List.getElem_map] using hh
  refine ⟨hFaces,nonincident_recorded_word_of_pointwise_predecessors z V ?_⟩
  intro j
  let j' : Fin w.length := ⟨j.val,by simpa [V,nativeNonincidentVisits,w] using j.isLt⟩
  have hJP : V.get j=visit P (W.caller B hinit j') (W.caller B hinit j',W.key j') := by
    rw [List.get_eq_getElem]
    simp [V,nativeNonincidentVisits,j',P]
  have hCat := forwardDecodedCaller_eligible B hinit z W.inPool W.noRepeated j'
  have hSpec := (visit_spec P hCat).2
  change ((visit P (W.caller B hinit j') (W.caller B hinit j',W.key j')).pivot false,
      (visit P (W.caller B hinit j') (W.caller B hinit j',W.key j')).pivot true) ∈
        (physicalCall (W.caller B hinit j')).focus at hSpec
  rw [←hJP,show (physicalCall (W.caller B hinit j')).focus =
    {forwardDecodedPivot z W.inPool j'} from forwardDecodedCaller_focus B hinit z W.inPool j'] at hSpec
  have hPV := Finset.mem_singleton.mp hSpec
  have hE := (forwardDecodedPivot_mem z W.inPool j').2
  have hIn : forwardDecodedPivot z W.inPool j'∈g.toFinset :=
    List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit (W.key j').val
      (List.mem_toFinset.mp (W.key j').property))) _ (mem_faceEdges.mp hE))
  have hOrder : (V.get j).pivot false≤(V.get j).pivot true := by
    have h := hCanon _ hIn
    rw [←hPV] at h
    exact h.le
  rw [edge_of_le hOrder,hPV]
  have hHead := (forwardDecodedPivot_mem z W.inPool j').1
  rw [forward_head_all_left_previous] at hHead
  have sameEntry (L R : List Offer) (h : L=R) (hl : j.val<L.length) (hr : j.val<R.length) :
      L.get ⟨j.val,hl⟩=R.get ⟨j.val,hr⟩ := by subst R; rfl
  have hj : j.val<A.length := by simpa [V,nativeNonincidentVisits] using j.isLt
  rw [sameEntry _ _ (congrArg (List.cons z) hFaces) _ (by simp; omega)]
  exact hHead

/-- Forgetting paid subqueries is literal fuel-zero replay. The physical
word and its registered parent coordinates are unchanged. -/
theorem native_nonincident_visits_are_word_only
    {d B : ℕ} {g : Graph} {os : List Offer}
    {label : Fin d≃OfferType os} {i : Fin d} {w : List (ForwardArm×Offer)}
    (W : NativeForwardWord os label i w)
    (hinit : ∀ T∈os,Eligible g T)
    (get : Fin w.length→Address Unit g os B→ℝ) :
    let P := actualPresentation Unit g os B hinit
    timelineVisits P (forwardPaidCompilation P 0
      (List.ofFn (mixedForwardNamedJob W.key (W.caller B hinit) get))) =
        nativeNonincidentVisits (B:=B) W hinit := by
  intro P
  rw [word_only_exact_visits,List.map_ofFn]
  rfl

end
end JSP960.TrueFourCycle
