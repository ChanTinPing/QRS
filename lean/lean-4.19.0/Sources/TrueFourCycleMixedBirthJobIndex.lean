module

public import TrueFourCycleActualJobPaidOrder
@[expose] public section

/-! Explicit indexing of a genuine first-introduction by its job:
physical birth rank and source-job index are compatible, and the
exact same source produces the registered component in the ledger. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section

variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

def mixedPhysicalBirths (P : Presentation O C g os) (k : ℕ)
    (seen : Finset ℕ) (Js : List (MixedJob O C V)) : List PivotVisit :=
  firstIntroductions seen (timelineVisits P (mixedTrace P k Js))

private theorem tagged_birth_length (P : Presentation O C g os) (k : ℕ)
    (seen : Finset ℕ) (Js : List (MixedJob O C V)) :
    (taggedMixedBirths P k seen Js).length = (mixedPhysicalBirths P k seen Js).length := by
  simpa only [List.length_map,mixedPhysicalBirths] using
    congrArg List.length (taggedMixedBirths_values P k seen Js)

def physicalBirthToTagIndex (P : Presentation O C g os) (k : ℕ)
    (seen : Finset ℕ) (Js : List (MixedJob O C V))
    (i : Fin (mixedPhysicalBirths P k seen Js).length) :
    Fin (taggedMixedBirths P k seen Js).length :=
  ⟨i.val,by rw [tagged_birth_length]; exact i.isLt⟩

def mixedBirthJobTag (P : Presentation O C g os) (k : ℕ)
    (seen : Finset ℕ) (Js : List (MixedJob O C V))
    (i : Fin (mixedPhysicalBirths P k seen Js).length) : ℕ :=
  ((taggedMixedBirths P k seen Js).get (physicalBirthToTagIndex P k seen Js i)).1

theorem mixedBirthJobTag_mono (P : Presentation O C g os) (k : ℕ)
    (seen : Finset ℕ) (Js : List (MixedJob O C V))
    {i j : Fin (mixedPhysicalBirths P k seen Js).length} (h : i.val ≤ j.val) :
    mixedBirthJobTag P k seen Js i ≤ mixedBirthJobTag P k seen Js j := by
  rcases eq_or_lt_of_le h with he | h'
  · rw [show i = j from Fin.ext he]
  · exact (List.pairwise_iff_get.mp (taggedMixedBirths_job_order P k seen Js))
      (physicalBirthToTagIndex P k seen Js i) (physicalBirthToTagIndex P k seen Js j) h'

private theorem mixedBirth_tagget_equation (P : Presentation O C g os) (k : ℕ)
    (seen : Finset ℕ) (Js : List (MixedJob O C V))
    (i : Fin (mixedPhysicalBirths P k seen Js).length) :
    ((taggedMixedBirths P k seen Js).get (physicalBirthToTagIndex P k seen Js i)).2 =
      (mixedPhysicalBirths P k seen Js).get i := by
  have hEq := taggedMixedBirths_values P k seen Js
  have hP : ((taggedMixedBirths P k seen Js).map Prod.snd)[i.val]? =
      (mixedPhysicalBirths P k seen Js)[i.val]? :=
    congrArg (fun l : List PivotVisit => l[i.val]?) hEq
  rw [List.getElem?_map] at hP
  have hi := (physicalBirthToTagIndex P k seen Js i).isLt
  change i.val < (taggedMixedBirths P k seen Js).length at hi
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem i.isLt] at hP
  exact Option.some.inj hP

theorem mixedBirthJobTag_legitimate_registration (P : Presentation O C g os) (k : ℕ)
    (seen : Finset ℕ) (Js : List (MixedJob O C V))
    (hSeen : ∀ J ∈ Js, coversFocus seen (P.data J.root).focus)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset)
    (i : Fin (mixedPhysicalBirths P k seen Js).length) (b : Bool) :
    let L := (mixedTrace_chronology P k Js seen hSeen).birthLog P hHost hCanon hSeed
    ∃ pre J post, Js = pre ++ J::post ∧ mixedBirthJobTag P k seen Js i = pre.length ∧
      registeredDuringJob P L (advance P seen (mixedTrace P k pre)) (mixedJobTrace P k J)
        (bornResource L i b) := by
  dsimp only
  let H := mixedTrace_chronology P k Js seen hSeen
  let L := H.birthLog P hHost hCanon hSeed
  let v := (taggedMixedBirths P k seen Js).get (physicalBirthToTagIndex P k seen Js i)
  obtain ⟨pre,J,post,hEq,hTag,hV⟩ := taggedMixedBirths_job_split P k seen Js v (List.get_mem _ _)
  have hV0 := mixedBirth_tagget_equation P k seen Js i
  refine ⟨pre,J,post,hEq,hTag,v.2,hV,i,b,rfl,?_,?_⟩
  · exact congrArg PivotVisit.third hV0
  · exact congrArg PivotVisit.pivot hV0

theorem mixedBirthJobTag_lt_len (P : Presentation O C g os) (k : ℕ)
    (seen : Finset ℕ) (Js : List (MixedJob O C V))
    (i : Fin (mixedPhysicalBirths P k seen Js).length) :
    mixedBirthJobTag P k seen Js i < Js.length := by
  let v := (taggedMixedBirths P k seen Js).get (physicalBirthToTagIndex P k seen Js i)
  obtain ⟨pre,J,post,hEq,hTag,_⟩ := taggedMixedBirths_job_split P k seen Js v (List.get_mem _ _)
  change v.1 < Js.length
  rw [hEq,hTag]
  simp

end
end JSP960.TrueFourCycle

