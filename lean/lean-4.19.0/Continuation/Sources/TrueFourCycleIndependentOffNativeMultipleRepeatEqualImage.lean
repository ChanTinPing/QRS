module

public import TrueFourCycleIndependentOffNativeMultipleRepeatTagReadback
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offNativeMultiEqualPacket (N d : ℕ) (A : Finset Offer) (G : Graph)
    (l r k : ℕ) (D : DegreeGateForkPlanCode k (l-k) (r-k)) (j : DegreeGateRepeatPattern l r k) :
    Finset DegreeGateHostMarkedObject :=
  let R := degreeGateEarlierForkSlots l j.1.val j.2.1.val k
  let s := R.card
  let u := l+(r-k)
  let Z := degreeGateRepeatSchedule u j.2.2.val R
  let P := degreeGateReindexPlan (degreeGateForkPlan k (l-k) (r-k) D) Z
  let ends := degreeGateCountDecodedEnds (N:=N) (s:=s) A l r k (degreeGateForkBit D) D.2 Z
  ((offNativeRepeatTagRoster (u-s) 2).filter fun Q =>
    Q.count .repeated=2 ∧ Q.count .fresh+2=u-s).biUnion fun Q =>
    (degreeGateHostChordSlots s P).biUnion fun x =>
      (offNativeActualMultiRepeatPaidInventory N s d A Q P x (degreeGateCountReplayParent P)
        degreeGateCountPrefix
        (fun g L => let E := ends g L
                    (liveProposals A G).filter fun t =>
                      canonicalEdge E.1.1 E.1.2∈t.edges ∧ canonicalEdge E.2.1 E.2.2∈t.edges) G).image
        fun (I,L,t) => degreeGateCountDecode A l r k (degreeGateForkBit D) D.2 Z I L t

def offNativeMultiEqualPaidImage (N d : ℕ) (A : Finset Offer) (G : Graph) (l r k : ℕ) :
    Finset DegreeGateHostMarkedObject :=
  (offNativeSharedUnequalForcedPlans k (l-k) (r-k)).biUnion fun D =>
    (degreeGateRepeatPatterns l r k).biUnion fun j => offNativeMultiEqualPacket N d A G l r k D j

/-- This reads the exact live completion already used by the
physical mark; the tag code is its own finite slot set. -/
theorem off_native_multi_equal_packet_insert (N d : ℕ) (A : Finset Offer) (G : Graph)
    (l r k : ℕ) (D : DegreeGateForkPlanCode k (l-k) (r-k)) (j : DegreeGateRepeatPattern l r k)
    (Q : List DegreeGateCompletionSlot) (x : Edge) (O : List ℕ) (τ : Offer) :
    let R := degreeGateEarlierForkSlots l j.1.val j.2.1.val k
    let s := R.card
    let u := l+(r-k)
    let Z := degreeGateRepeatSchedule u j.2.2.val R
    let P := degreeGateReindexPlan (degreeGateForkPlan k (l-k) (r-k) D) Z
    let ends := degreeGateCountDecodedEnds (N:=N) (s:=s) A l r k (degreeGateForkBit D) D.2 Z
    ∀ (I : DegreeGatePlanLabels N s),
    x∈degreeGateHostChordSlots s P → O.length=u → Q.count .repeated=2 → Q.count .fresh+2=u-s →
    (I,O,τ)∈offNativeActualMultiRepeatPaidInventory N s d A Q P x (degreeGateCountReplayParent P)
      degreeGateCountPrefix (fun g L => let E := ends g L
          (liveProposals A G).filter fun t =>
            canonicalEdge E.1.1 E.1.2∈t.edges ∧ canonicalEdge E.2.1 E.2.2∈t.edges) G →
    degreeGateCountDecode A l r k (degreeGateForkBit D) D.2 Z I O τ∈
      offNativeMultiEqualPacket N d A G l r k D j := by
  intro R s u Z P ends I hx hO hRep hFresh hInv
  have hStock := hInv
  unfold offNativeActualMultiRepeatPaidInventory at hStock
  obtain ⟨I',_,hI'⟩ := mem_biUnion.mp hStock
  obtain ⟨O',hO',hτ⟩ := mem_biUnion.mp hI'
  obtain ⟨τ',_,heq⟩ := mem_image.mp hτ
  cases heq
  have hTag := off_native_actual_paid_tag_roster_mem _ _ _ d Q (degreeGateCountPrefix I) O hO' 2 hRep
  have hPre : (degreeGateCountPrefix I).length=s := by simp [degreeGateCountPrefix]
  rw [hO,hPre] at hTag
  exact mem_biUnion.mpr ⟨Q,mem_filter.mpr ⟨hTag,hRep,hFresh⟩,mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨(I,O,τ),hInv,rfl⟩⟩⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
