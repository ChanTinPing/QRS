module

public import TrueFourCycleStoppedMixedPaidOrder
public import TrueFourCycleMixedLexChamber
@[expose] public section

/-! Lexicographic clock chamber from the actual stopped mixed forest,
including marks added at the extra cap. The partial job carries its
original decreasing marks, not newly sampled times. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section

set_option maxHeartbeats 1700000 in
theorem actual_stopped_mixed_decoded_lex_clock_order
    {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (k : ℕ) (seen : Finset ℕ)
    (Js : List (MixedJob O C V))
    (roots : Set C) (hRootSet : ∀ J ∈ Js, J.root ∈ roots)
    (hSeen : ∀ J ∈ Js, coversFocus seen (P.data J.root).focus)
    (hRoot : ∀ J ∈ Js, (P.data J.root).parent = none)
    (prio : MixedJob O C V → Offer → V) (hPrio : ∀ J ∈ Js, J.get = prio J ∘ P.kind)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true) (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (xs : List (Action C O)) (hPrefix : xs <+: mixedTrace P k Js)
    (ty : Fin (firstIntroductions seen (timelineVisits P xs)).length → Offer)
    (M : Finset Edge) :
    let H : Chronology P seen xs := by
      obtain ⟨r,hr⟩ := hPrefix
      exact Chronology.prefix P (hr.symm ▸ mixedTrace_chronology P k Js seen hSeen)
    let L := H.birthLog P hHost hCanon hSeed
    L.repairMarks offers ⊆ M →
    (∀ i, faceVerts (ty i) = L.birthVertices i) →
    (∀ i, L.parent i false ≤ L.parent i true) →
    ∀ (F : LabelledPlane (Edge ⊕ Fin (firstIntroductions seen (timelineVisits P xs)).length)),
      (∀ x p, (x,p) ∈ F.entries none ↔
        x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p) →
      ∀ (tag : Offer → ℕ) (t : Offer → V),
        (∀ i, tag (ty i) = mixedBirthJobTag P k seen Js (stoppedMixedBirthIndex P k Js seen hPrefix i)) →
        (∀ i, t (ty i) = clockAtPhysicalBirthJob P k seen Js prio
            (stoppedMixedBirthIndex P k Js seen hPrefix i) (ty i)) →
        (F.mapNodes L.visibleShapeNode).shapeClockOrder M (mixedLexClock tag t) := by
  intro H L hMarks hTy hOrient F hF tag t hTag hT
  apply (L.shapeClockOrder_iff M F hF hOrient ty hTy (mixedLexClock tag t)).mpr
  intro e f hStep
  have hE := L.resourceType_owned_on_chain M ty hTy hStep.1
  have hF' := L.resourceType_owned_on_chain M ty hTy hStep.2.1
  obtain ⟨i,b,rfl,_⟩ := hE
  obtain ⟨j,c,rfl,_⟩ := hF'
  have he : L.ownsType (bornResource L i b) (ty i) := ⟨i,b,rfl,hTy i⟩
  have hf : L.ownsType (bornResource L j c) (ty j) := ⟨j,c,rfl,hTy j⟩
  have hh := actual_stopped_mixed_repair_birth_pair_order P k seen Js roots hRootSet hSeen hRoot prio
    hPrio hHost hCanon seed hSeed hEnabled hRoots offers hOffer xs hPrefix M i j b c (ty i) (ty j) hMarks hStep he hf
  erw [L.resourceType_born,L.resourceType_born,mixedLexClock_lt_iff,hTag,hTag,hT,hT]
  rcases lt_or_eq_of_le hh.1 with hlt | hEq
  · exact Or.inl hlt
  · exact Or.inr ⟨hEq,hh.2 hEq⟩

end
end JSP960.TrueFourCycle
