module

public import TrueFourCycleHigherOffTypedActualRank
public import TrueFourCycleHigherOffOpenUnit
public import TrueFourCycleHigherOffReplicaReadout
public import TrueFourCycleHigherOffSelectedPlanReplay
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CodegreeMomentAssembly MeasureTheory
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem higher_off_actual_typed_slot_bit {Root : Type*} {g : Graph} {os : List Offer} {B W : ℕ}
    (hinit : ∀ U∈os,Eligible g U) (hg : g.Nodup) (hos : os.Nodup)
    (x : OfferType os×Fin W→ℝ) (w : Fin W) (fuel : ℕ)
    (hClock : higherOffTerminalClockGate fuel x) (hOpen : ∀ i,x i<1)
    (c : Call Root g os B) (e : Edge)
    (hParent : (physicalCall c).parent=none) (hFocus : (physicalCall c).focus={e}) :
    let P := actualPresentation Root g os B hinit
    bit (timed (higherOffSelectedGet Prod.snd x w) P.catalog P.next fuel c 1).2 =
      offSurvival os.toFinset.toList (rosterClock os.toFinset (fun u=>x (u,w))) g e 1 := by
  intro P
  let prio := rawReplicaPriority os x (fun _=>w)
  let ord := openedOrder os.toFinset.toList prio 1
  have hUnit (U : Offer) (hU : U∈os.toFinset) : prio U<1 := by
    change rawReplicaPriority os x (fun _=>w) (⟨U,hU⟩ : OfferType os).val < 1
    rw [rawReplicaPriority_on_type]
    exact hOpen _
  have hInj : Set.InjOn prio {U | U∈os.toFinset.toList} := by
    intro U hU V hV hUV
    let i : OfferType os := ⟨U,Finset.mem_toList.mp hU⟩
    let j : OfferType os := ⟨V,Finset.mem_toList.mp hV⟩
    have h : i=j := rawReplicaPriority_injective_on_offers x hClock.1 (fun _=>w) hUV
    exact congrArg Subtype.val h
  have hOrd : ord.Perm os :=
    (List.perm_ext_iff_of_nodup
      (openedOrder_nodup (Finset.nodup_toList _) prio 1) hos).mpr (fun U=>by
        rw [mem_openedOrder,Finset.mem_toList,List.mem_toFinset]
        exact ⟨And.left,fun hU=>⟨hU,(hUnit U (List.mem_toFinset.mpr hU)).le⟩⟩)
  have hs : ord.Pairwise (fun U V=>prio U<prio V) :=
    openedOrder_sorted (Finset.nodup_toList _) prio hInj 1
  have hOrdOpen : ∀ U∈ord,prio U<1 :=
    fun U hU=>hUnit U (List.mem_toFinset.mpr (hOrd.mem_iff.mp hU))
  have hNo := genuine_rawReach_excluded_by_offer_cap P prio fuel c (1:ℝ) (hClock.2.2 _)
  have hExact := higher_off_timed_singleton_is_masked_scan P hg prio ord hOrd hs hOrdOpen
    fuel c e hNo hParent hFocus
  have hGet : higherOffSelectedGet Prod.snd x w=prio ∘ P.kind := by
    funext o
    change x (o.2,w)=rawReplicaPriority os x (fun _=>w) o.2.val
    rw [rawReplicaPriority_on_type]
  have hPrio : prio=rosterClock os.toFinset (fun u=>x (u,w)) := rfl
  rw [hGet,←hPrio]
  change bit (timed (prio ∘ P.kind) P.catalog P.next fuel c 1).2 = pind (e ∈ (scan g ord).1)
  unfold bit pind
  by_cases h : (timed (prio ∘ P.kind) P.catalog P.next fuel c 1).2=true
  · simp [h,show e∈(scan g ord).1 from hExact.mp h]
  · simp [h,show e∉(scan g ord).1 from fun he=>h (hExact.mpr he)]

#print axioms higher_off_actual_typed_slot_bit
end
end JSP960.TrueFourCycle
