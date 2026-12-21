module

public import TrueFourCycleLongInjectiveCountedTrunkEquiv
public import TrueFourCycleLongInjectiveActualShapeRoster
public import TrueFourCycleLongInjectiveShapeCountFold
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

abbrev LongInjectivePhysicalCountedTrunk (N k : ℕ) (G : Graph) (e : CutEdge G) :=
  LongInjectiveCountedTrunk
    (T:=liveProposals (physicalCompleteOffers N) G) (fun _ ht=>(mem_filter.mp ht).2) e k

def LongInjectivePhysicalCountedTrunk.frame {N k : ℕ} {G : Graph} {e : CutEdge G}
    (t : LongInjectivePhysicalCountedTrunk N k G e)
    (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hSort : ∀ f∈G.toFinset,f.1<f.2)
    (q : ↥(longInjectiveActualForkRoles t.pivot.val t.birth.val)) :
    LongInjectiveFixedFrame N k G e t.word :=
  longInjective_actual_frame_choice N k G e t.pivot hComp hSort t.birth
    (mem_faceEdges.mp ((mem_physicalFace G (liveProposals (physicalCompleteOffers N) G)
      (fun _ h=>(mem_filter.mp h).2) t.birth t.pivot).mp t.inFace))
    t.word t.length t.chain t.noBad q

def LongInjectiveShapeKey (N k a b : ℕ) (G : Graph) (e : CutEdge G)
    (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hSort : ∀ f∈G.toFinset,f.1<f.2) :=
  Σ t : LongInjectivePhysicalCountedTrunk N k G e,
    Σ q : ↥(longInjectiveActualForkRoles t.pivot.val t.birth.val),
      {P : List ℕ×List ℕ // (t.frame hComp hSort q).Paths a b P}

/-- The forward map to the original compatible carrier, including
the original closing type. Its specification retains exact rooted
words, not just graph support or a count bound. -/
theorem longInjective_shape_key_has_native
    (N d k a b : ℕ) (G : Graph) (e : CutEdge G)
    (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hSort : ∀ f∈G.toFinset,f.1<f.2)
    (hLong : 2≤a+b) (ha : a+1<d) (hb : b+1<d) (x : LongInjectiveShapeKey N k a b G e hComp hSort) :
    let t := x.1
    let q := x.2.1
    let P := x.2.2.val
    let F := t.frame hComp hSort q
    ∃ z : Σ τ : CutFace (liveProposals (physicalCompleteOffers N) G),
      OffShortNativeCompatibleSigma N d a b k G τ.val e,
      z.2.2.val=t.word ∧ z.2.1.val.val.1=t.pivot.val ∧
        longInjectiveLocalDecodes a b z.2.1.val.val (F.geom P) := by
  intro t q P F
  obtain ⟨v,hD⟩ := longInjective_fixed_frame_path_to_native F d a b hLong ha hb P x.2.2.property
  exact ⟨⟨v.1,v.2.val.val⟩,v.2.val.property,v.2.property.1,hD⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
