module

public import TrueFourCycleNativeMixedConeDistinctPositive
@[expose] public section

/-! Canonical private logical address of a captured ordinary branch.
Retain precisely the maximal newest noncore prefix of the actual
reverse address word; its nearest named parent and every older
preplanted gate are discarded. A reset uses the attachment singleton
at the first ordinary candidate and preserves the physical child
positions thereafter. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def ordinaryPrivateTail (ban : Finset Offer) : List (OfferType os) → List (OfferType (trimOffers os ban))
  | [] => []
  | a::rest => if h : a.val∈ban then [] else trimmedPresentType ban a h :: ordinaryPrivateTail ban rest

theorem ordinaryPrivateTail_length_le (ban : Finset Offer) (xs : List (OfferType os)) :
    (ordinaryPrivateTail ban xs).length≤xs.length := by
  induction xs with
  | nil => simp [ordinaryPrivateTail]
  | cons a xs ih =>
    by_cases h : a.val∈ban
    · simp [ordinaryPrivateTail,h]
    · simpa only [ordinaryPrivateTail,dite_eq_right h,List.length_cons,Nat.succ_le_succ_iff] using ih

def logicalPrivateReroot (ban : Finset Offer) (e : HostEdge g)
    (c : Call Root g os B) : Call Unit g (trimOffers os ban) B := by
  classical
  let xs := ordinaryPrivateTail ban c.history.back
  exact ⟨(),⟨xs,(ordinaryPrivateTail_length_le ban c.history.back).trans c.history.bounded⟩,
    if xs=[] then {e} else c.focus,xs.head?⟩

def logicalPrivateAddress (ban : Finset Offer) (e : HostEdge g)
    (o : Address Root g os B) (ho : o.2.val∉ban) :
    Address Unit g (trimOffers os ban) B :=
  (logicalPrivateReroot ban e o.1,trimmedPresentType ban o.2 ho)

theorem logicalPrivateReroot_focus_at_start (ban : Finset Offer) (e : HostEdge g)
    (c : Call Root g os B) (h : ordinaryPrivateTail ban c.history.back=[]) :
    (logicalPrivateReroot ban e c).focus={e} :=
  by classical simp [logicalPrivateReroot,h]

theorem logicalPrivateReroot_focus_after_start (ban : Finset Offer) (e : HostEdge g)
    (c : Call Root g os B) (h : ordinaryPrivateTail ban c.history.back≠[]) :
    (logicalPrivateReroot ban e c).focus=c.focus :=
  by classical simp [logicalPrivateReroot,h]

theorem logicalPrivateReroot_at_start
    (ban : Finset Offer) (e : HostEdge g) (c : Call Root g os B)
    (h : ordinaryPrivateTail ban c.history.back=[]) :
    logicalPrivateReroot ban e c=rootCall () {e} := by
  classical
  unfold logicalPrivateReroot rootCall History.empty
  simp only [h,ite_true,List.head?_nil]

theorem logicalPrivateReroot_nextCall
    (ban : Finset Offer) (e : HostEdge g) (o : Address Root g os B) (ho : o.2.val∉ban)
    (hB : o.1.history.back.length<B)
    (hFront : ∀ f : HostEdge g,f.val∈o.2.val.edges →
      (f.val∈(physicalCall o.1).focus ↔ f.val∈physicalFocus (logicalPrivateReroot ban e o.1).focus)) :
    logicalPrivateReroot ban e (nextCall o)=nextCall (logicalPrivateAddress ban e o ho) := by
  classical
  let a := trimmedPresentType ban o.2 ho
  let trail := ordinaryPrivateTail ban o.1.history.back
  have hOld : (nextCall o).history.back=o.2::o.1.history.back :=
    History.push_back_of_lt _ _ hB
  have hTail : ordinaryPrivateTail ban (nextCall o).history.back=a::trail := by
    rw [hOld,ordinaryPrivateTail,dite_eq_right ho]
  have hNew : (nextCall (logicalPrivateAddress ban e o ho)).history.back=a::trail := by
    change ((logicalPrivateReroot ban e o.1).history.push a).back=_
    exact History.push_back_of_lt _ _ ((ordinaryPrivateTail_length_le ban o.1.history.back).trans_lt hB)
  have hF : (nextCall o).focus=(nextCall (logicalPrivateAddress ban e o ho)).focus := by
    ext x
    change x ∈ (Finset.univ : Finset (HostEdge g)).filter
      (fun f => f.val ∈ o.2.val.edges ∧ f.val ∉ physicalFocus o.1.focus) ↔
        x ∈ (Finset.univ : Finset (HostEdge g)).filter
          (fun f => f.val ∈ o.2.val.edges ∧
            f.val ∉ physicalFocus (logicalPrivateReroot ban e o.1).focus)
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      exact ⟨h.1,fun hN=>h.2 ((hFront _ h.1).mpr hN)⟩
    · intro h
      exact ⟨h.1,fun hN=>h.2 ((hFront _ h.1).mp hN)⟩
  have hF' : (logicalPrivateReroot ban e (nextCall o)).focus=(nextCall (logicalPrivateAddress ban e o ho)).focus := by
    rw [logicalPrivateReroot_focus_after_start ban e _ (by rw [hTail]; simp),hF]
  have hB' : (logicalPrivateReroot ban e (nextCall o)).history.back=(nextCall (logicalPrivateAddress ban e o ho)).history.back :=
    hTail.trans hNew.symm
  have hPr : (logicalPrivateReroot ban e (nextCall o)).parent=(nextCall (logicalPrivateAddress ban e o ho)).parent := by
    change (ordinaryPrivateTail ban (nextCall o).history.back).head?=some a
    rw [hTail,List.head?_cons]
  have hHist : (logicalPrivateReroot ban e (nextCall o)).history=(nextCall (logicalPrivateAddress ban e o ho)).history := by
    cases h₀ : (logicalPrivateReroot ban e (nextCall o)).history
    cases h₁ : (nextCall (logicalPrivateAddress ban e o ho)).history
    simp_all
  cases h₀ : logicalPrivateReroot ban e (nextCall o)
  cases h₁ : nextCall (logicalPrivateAddress ban e o ho)
  simp_all

end
end JSP960.TrueFourCycle

