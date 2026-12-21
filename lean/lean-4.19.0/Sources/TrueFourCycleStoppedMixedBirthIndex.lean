module

public import TrueFourCycleStoppedMixedHistory
public import TrueFourCycleActualSourcePosition
@[expose] public section

/-! A birth in the genuinely stopped mixed sweep has the same
physical first-introduction index and exact source ledger as in
the full sweep. It retains that source even when identical actions
are repeated across worlds later in the full sequence. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section

variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

theorem stoppedBirths_prefix_mixedBirths
    (P : Presentation O C g os) (D : ℕ) (Js : List (MixedJob O C V))
    (seen : Finset ℕ) {xs : List (Action C O)} (hPrefix : xs <+: mixedTrace P D Js) :
    firstIntroductions seen (timelineVisits P xs) <+: mixedPhysicalBirths P D seen Js := by
  obtain ⟨ys,hys⟩ := hPrefix
  unfold mixedPhysicalBirths
  rw [← hys,timelineVisits_append,firstIntroductions_append]
  exact List.prefix_append _ _

def stoppedMixedBirthIndex
    (P : Presentation O C g os) (D : ℕ) (Js : List (MixedJob O C V))
    (seen : Finset ℕ) {xs : List (Action C O)} (hPrefix : xs <+: mixedTrace P D Js)
    (i : Fin (firstIntroductions seen (timelineVisits P xs)).length) :
    Fin (mixedPhysicalBirths P D seen Js).length :=
  ⟨i.val,i.isLt.trans_le (stoppedBirths_prefix_mixedBirths P D Js seen hPrefix).length_le⟩

theorem stoppedMixedBirth_get
    (P : Presentation O C g os) (D : ℕ) (Js : List (MixedJob O C V))
    (seen : Finset ℕ) {xs : List (Action C O)} (hPrefix : xs <+: mixedTrace P D Js)
    (i : Fin (firstIntroductions seen (timelineVisits P xs)).length) :
    (mixedPhysicalBirths P D seen Js).get (stoppedMixedBirthIndex P D Js seen hPrefix i) =
      (firstIntroductions seen (timelineVisits P xs)).get i := by
  obtain ⟨tail,hTail⟩ := stoppedBirths_prefix_mixedBirths P D Js seen hPrefix
  have hEq := congrArg (fun l : List PivotVisit => l[i.val]?) hTail
  dsimp only at hEq
  have h₁ := (stoppedMixedBirthIndex P D Js seen hPrefix i).isLt
  change i.val < (mixedPhysicalBirths P D seen Js).length at h₁
  rw [List.getElem?_append_left i.isLt,List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem h₁] at hEq
  exact Option.some.inj hEq.symm

theorem stopped_actual_fresh_birth_source_job
    (P : Presentation O C g os) (D : ℕ) (Js : List (MixedJob O C V))
    (seen : Finset ℕ) {xs : List (Action C O)} (hPrefix : xs <+: mixedTrace P D Js)
    (hSeen : ∀ J ∈ Js, coversFocus seen (P.data J.root).focus)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset)
    (i : Fin (firstIntroductions seen (timelineVisits P xs)).length)
    {u v : List (Action C O)} {c : C} {o : O}
    (hTrace : xs = u++Action.invoke c o::v)
    (hV : (visit P c o).third = ((firstIntroductions seen (timelineVisits P xs)).get i).third)
    (hFresh : (visit P c o).third ∉ advance P seen u) :
    ∃ pre J post before after,
      Js = pre ++ J::post ∧
      mixedBirthJobTag P D seen Js (stoppedMixedBirthIndex P D Js seen hPrefix i) = pre.length ∧
      mixedJobTrace P D J = before ++ Action.invoke c o :: after ∧
      u = mixedTrace P D pre ++ before := by
  let j := stoppedMixedBirthIndex P D Js seen hPrefix i
  have hGets := stoppedMixedBirth_get P D Js seen hPrefix i
  let H := mixedTrace_chronology P D Js seen hSeen
  let L := H.birthLog P hHost hCanon hSeed
  have hL : L.label j = ((firstIntroductions seen (timelineVisits P xs)).get i).third :=
    congrArg PivotVisit.third hGets
  obtain ⟨tail,hTail⟩ := hPrefix
  have hTraceFull : mixedTrace P D Js = u++Action.invoke c o::(v++tail) := by
    rw [← hTail,hTrace]
    simp only [List.append_assoc,List.cons_append]
  exact mixed_fresh_invocation_source_job P D seen Js hSeen hHost hCanon seed hSeed
    j hTraceFull (hV.trans hL.symm) hFresh

end
end JSP960.TrueFourCycle
