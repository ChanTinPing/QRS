module

public import TrueFourCycleIndependentOffNativeMultipleRepeatDisjointMark
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offNativeMultiDisjointPacket (equal : Bool) (N d : ℕ) (A : Finset Offer) (G : Graph)
    (l r k : ℕ) (D : DegreeGateForkPlanCode k (l-k) (r-k)) (j : DegreeGateRepeatPattern l r k) :
    Finset DegreeGateHostMarkedObject :=
  let R := degreeGateEarlierForkSlots l j.1.val j.2.1.val k
  let s := R.card
  let u := l+(r-k)
  let Z := degreeGateRepeatSchedule u j.2.2.val R
  let P := degreeGateReindexPlan (degreeGateForkPlan k (l-k) (r-k) D) Z
  ((offNativeRepeatTagRoster (u-s) (offNativeDisjointRepeatQuota equal)).filter fun Q =>
    Q.count .repeated=offNativeDisjointRepeatQuota equal ∧ Q.count .fresh+offNativeDisjointRepeatQuota equal=u-s).biUnion fun Q =>
    (degreeGateHostChordSlots s P).biUnion fun x =>
      (offNativeActualMultiRepeatPaidInventory N s d A Q P x (degreeGateCountReplayParent P)
        degreeGateCountPrefix
        (offNativeDisjointDecodedMarks equal A G l r k (degreeGateForkBit D) D.2 Z) G).image
        fun (I,L,t) => degreeGateCountDecode A l r k (degreeGateForkBit D) D.2 Z I L t

def offNativeMultiDisjointPaidImage (equal : Bool) (N d : ℕ) (A : Finset Offer) (G : Graph) (l r k : ℕ) :
    Finset DegreeGateHostMarkedObject :=
  (univ : Finset (DegreeGateForkPlanCode k (l-k) (r-k))).biUnion fun D =>
    (degreeGateRepeatPatterns l r k).biUnion fun j => offNativeMultiDisjointPacket equal N d A G l r k D j

/-- This reads the exact live completion already used by the
physical mark; the tag code is its own finite slot set. -/
theorem off_native_multi_disjoint_packet_insert (equal : Bool) (N d : ℕ) (A : Finset Offer) (G : Graph)
    (l r k : ℕ) (D : DegreeGateForkPlanCode k (l-k) (r-k)) (j : DegreeGateRepeatPattern l r k)
    (Q : List DegreeGateCompletionSlot) (x : Edge) (O : List ℕ) (τ : Offer) :
    let R := degreeGateEarlierForkSlots l j.1.val j.2.1.val k
    let s := R.card
    let u := l+(r-k)
    let Z := degreeGateRepeatSchedule u j.2.2.val R
    let P := degreeGateReindexPlan (degreeGateForkPlan k (l-k) (r-k) D) Z
    ∀ (I : DegreeGatePlanLabels N s),
    x∈degreeGateHostChordSlots s P → O.length=u → Q.count .repeated=offNativeDisjointRepeatQuota equal → Q.count .fresh+offNativeDisjointRepeatQuota equal=u-s →
    (I,O,τ)∈offNativeActualMultiRepeatPaidInventory N s d A Q P x (degreeGateCountReplayParent P)
      degreeGateCountPrefix (offNativeDisjointDecodedMarks equal A G l r k (degreeGateForkBit D) D.2 Z) G →
    degreeGateCountDecode A l r k (degreeGateForkBit D) D.2 Z I O τ∈
      offNativeMultiDisjointPacket equal N d A G l r k D j := by
  intro R s u Z P I hx hO hRep hFresh hInv
  have hStock := hInv
  unfold offNativeActualMultiRepeatPaidInventory at hStock
  obtain ⟨I',_,hI'⟩ := mem_biUnion.mp hStock
  obtain ⟨O',hO',hτ⟩ := mem_biUnion.mp hI'
  obtain ⟨τ',_,heq⟩ := mem_image.mp hτ
  cases heq
  have hTag := off_native_actual_paid_tag_roster_mem _ _ _ d Q (degreeGateCountPrefix I) O hO' (offNativeDisjointRepeatQuota equal) hRep
  have hPre : (degreeGateCountPrefix I).length=s := by simp [degreeGateCountPrefix]
  rw [hO,hPre] at hTag
  exact mem_biUnion.mpr ⟨Q,mem_filter.mpr ⟨hTag,hRep,hFresh⟩,mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨(I,O,τ),hInv,rfl⟩⟩⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
