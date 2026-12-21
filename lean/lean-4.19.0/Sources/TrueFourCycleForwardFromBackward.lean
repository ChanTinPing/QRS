module

public import TrueFourCyclePhysicalTraceFamily
public import TrueFourCycleForwardNativeAcceptingWorld
@[expose] public section

/-! A retargeted forward paid pair removes the earlier discrepant
spoke, although a backward successful child removed the outer call's
spoke instead. The required positive transcript is covered by the
two already present successful fragments: the outer parent's strict
earlier prefix and the successful child body. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 1050000 in
theorem forward_pair_supported_by_backward_successes
    {Root : Type*} {g : Graph} {os : List Offer} {L : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (p : OfferType os→ℝ) (hp : Function.Injective p) (k : ℕ)
    (outer : Call Root g os L) (a : Address Root g os L) (hA : a∈catalog outer)
    (dst : Call Root g os L) (e : Edge)
    (hDst : (physicalCall dst).focus=faceEdges a.2.val\{e})
    (hParent : (physicalCall dst).parent=some a.2.val)
    (hOuterContact : focusHasSingleContact outer)
    (hOuterParent : ∀ T : OfferType os,(physicalCall outer).parent=some T.val → p a.2≤p T)
    (hOuter : (timed (p ∘ Prod.snd) catalog nextCall k outer (p a.2)).2=true)
    (hChild : (timed (p ∘ Prod.snd) catalog nextCall k (nextCall a) (p a.2)).2=true) :
    let stamp := fun (_ : Call Root g os L) (o : Address Root g os L) => o.2.val
    let t := p a.2
    let q := timed (p ∘ Prod.snd) catalog nextCall k dst t
    let A := timed (p ∘ Prod.snd) catalog nextCall k outer t
    let B := timed (p ∘ Prod.snd) catalog nextCall k (nextCall a) t
    q.2=true ∧ ∀ T∈invocationCode stamp q.1,
      T∈invocationCode stamp A.1 ∨ T∈invocationCode stamp B.1 := by
  intro stamp t q A B
  let X := actualPresentation Root g os L hinit
  let d : Bool→Call Root g os L := fun x => if x then nextCall a else outer
  have hBody : (physicalCall (nextCall a)).focus=faceEdges a.2.val\(physicalCall outer).focus :=
    X.childFocus outer a hA
  have hPair : ∀ j,focusHasSingleContact (d j) := by
    intro j
    cases j with
    | false => exact hOuterContact
    | true =>
      apply parent_inside_focus_has_single_contact (nextCall a) a.2.val rfl
      rw [hBody]
      exact Finset.sdiff_subset
  have hFirst : ∀ u∈(physicalCall dst).focus,∃ j,u∈(physicalCall (d j)).focus := by
    intro u hu
    rw [hDst] at hu
    by_cases he : u∈(physicalCall outer).focus
    · exact ⟨false,he⟩
    · exact ⟨true,hBody.symm ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1,he⟩⟩
  have hLate : ∀ j (T : OfferType os),(physicalCall (d j)).parent=some T.val → t≤p T := by
    intro j T hT
    cases j with
    | false => exact hOuterParent T hT
    | true =>
      change some a.2.val=some T.val at hT
      have h : a.2=T := Subtype.ext (Option.some.inj hT)
      exact (congrArg p h).le
  have hPass : ∀ j,(timed (p ∘ Prod.snd) catalog nextCall k (d j) t).2=true := by
    intro j
    cases j <;> assumption
  have hContact : focusHasSingleContact dst :=
    parent_inside_focus_has_single_contact dst a.2.val hParent (hDst.symm ▸ Finset.sdiff_subset)
  obtain ⟨hQ,hSources⟩ := physical_successful_family_covers_replay hinit p hp k dst d t
    hContact hPair hFirst hLate hPass
  refine ⟨hQ,?_⟩
  intro T hT
  obtain ⟨j,hj⟩ := hSources T hT
  cases j
  · exact Or.inl hj
  · exact Or.inr hj

end
end JSP960.TrueFourCycle
