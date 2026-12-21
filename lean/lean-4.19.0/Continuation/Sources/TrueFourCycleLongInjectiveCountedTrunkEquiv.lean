module

public import TrueFourCycleLongInjectiveNativeFrameTrunk
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def longInjectiveForwardOfReverse {G : Graph} {T : Finset Offer}
    (D : List (OffNativeTrunkStep G T)) : DegreeGateWord :=
  (D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw

@[ext] structure LongInjectiveCountedTrunk {G : Graph} {T : Finset Offer}
    (hw : ∀ q∈T,Eligible G q) (e : CutEdge G) (k : ℕ) where
  pivot : CutEdge G
  birth : CutFace T
  word : List (OffNativeTrunkStep G T)
  length : word.length=k
  chain : offNativeTrunkChain hw pivot word e
  inFace : pivot∈physicalFace G T hw birth
  noBad : ∀ j,¬offFreshActualBadLabelAt (pivot,faceVerts birth.val) (word.map OffNativeTrunkStep.move) j
  allowed : degreeGateAllowedWord T e.val none (longInjectiveForwardOfReverse word)
  parent : birth.val∈degreeGateFirstOffers T pivot.val
    (degreeGateWordLast none (longInjectiveForwardOfReverse word))

/-- Exact count bridge for the common positive trunk alone. Neither
of the two directed child choices at its last common birth has
entered the counted roster yet. -/
def longInjective_counted_trunk_equiv
    {G : Graph} {T : Finset Offer} (hw : ∀ q∈T,Eligible G q)
    (e : CutEdge G) (he : e.val.1<e.val.2) (k : ℕ) :
    LongInjectiveCountedTrunk hw e k ≃
      ↥(longInjectiveLastBirthRoster T k e.val none (longInjectiveEdgeEnds e.val)) := by
  let R := longInjectiveLastBirthRoster T k e.val none (longInjectiveEdgeEnds e.val)
  let enc (p : LongInjectiveCountedTrunk hw e k) : ↥R := by
    have hp := (longInjective_native_trunk_roster_iff hw e p.pivot he p.word p.chain p.birth
      p.inFace p.allowed p.parent).mp p.noBad
    rw [p.length] at hp
    exact ⟨(longInjectiveForwardOfReverse p.word,p.birth.val),hp⟩
  refine Equiv.ofBijective enc ⟨?_,?_⟩
  · intro p p' H
    have h1 : longInjectiveForwardOfReverse p.word=longInjectiveForwardOfReverse p'.word :=
      congrArg (fun q : ↥R=>q.val.1) H
    have h2 : p.birth=p'.birth := Subtype.ext (congrArg (fun q : ↥R=>q.val.2) H)
    obtain ⟨hP,hD⟩ := longInjective_reverse_trunk_unique_of_raw hw e p.pivot p'.pivot
      p.word p'.word p.chain p'.chain h1
    exact LongInjectiveCountedTrunk.ext hP h2 hD
  · intro r
    obtain ⟨f,t,D,hT,hLen,hC,hF,hNo,hW⟩ :=
      longInjective_actual_trunk_roster_lift hw e he k r.val.1 r.val.2 r.property
    obtain ⟨_,hA,hB,_,_⟩ :=
      (longInjective_last_birth_roster_iff T k e.val none
        (longInjectiveEdgeEnds e.val) r.val.1 r.val.2).mp r.property
    have hPC := off_native_trunk_chain_reverse hw D f e hC
    have hEnd := off_native_decorated_raw_end hw _ e f hPC
    rw [hW] at hEnd
    rw [hEnd,←hT,←hW] at hB
    rw [←hT] at hNo
    rw [←hW] at hA
    let p : LongInjectiveCountedTrunk hw e k :=
      ⟨f,t,D,hLen,hC,hF,hNo,hA,hB⟩
    exact ⟨p,Subtype.ext (Prod.ext hW hT)⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
