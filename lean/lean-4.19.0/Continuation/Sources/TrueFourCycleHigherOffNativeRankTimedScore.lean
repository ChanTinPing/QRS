module

public import TrueFourCycleHigherOffNativeActiveIndex
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def higherOffPhysicalSigned {Root : Type*} {g : Graph} {os : List Offer} {B s : ℕ}
    (hi : ∀ U∈os,Eligible g U) (root : Fin s→Call Root g os B) (k : ℕ)
    (x : OfferType os×Fin (s+1)→ℝ) : ℝ :=
  let P := actualPresentation Root g os B hi
  let run (j : Fin (s+s)) :=
    let J := higherOffPhysicalJob root x j
    timed J.get P.catalog P.next k J.root J.cutoff
  ∏ i : Fin s,(bit (run (higherOffSharedJob i)).2-bit (run (higherOffPrivateJob i)).2)

def higherOffPhysicalRankSigned {g : Graph} {os : List Offer} {s : ℕ}
    (rim : Fin s→Edge) (x : OfferType os×Fin (s+1)→ℝ) : ℝ :=
  ∏ i : Fin s,
    (offSurvival os.toFinset.toList (rosterClock os.toFinset (fun o=>x (o,0))) g (rim i) 1 -
     offSurvival os.toFinset.toList (rosterClock os.toFinset (fun o=>x (o,i.succ))) g (rim i) 1)

/-- The signed score in the indexed native replay is the raw rank score itself
on the cap/open event. This applies before and after the same adaptive swap. -/
theorem higher_off_native_rank_score_of_timed {Root : Type*}
    {g : Graph} {os : List Offer} {B s : ℕ}
    (hi : ∀ U∈os,Eligible g U) (root : Fin s→Call Root g os B) (k : ℕ)
    (hg : g.Nodup) (hos : os.Nodup) (rim : Fin s→Edge)
    (hP : ∀ i,(physicalCall (root i)).parent=none)
    (hF : ∀ i,(physicalCall (root i)).focus={rim i})
    (x : OfferType os×Fin (s+1)→ℝ)
    (hCap : higherOffTerminalClockGate k x) (hOpen : ∀ j,x j<1) :
    higherOffPhysicalSigned hi root k x=higherOffPhysicalRankSigned (g:=g) rim x := by
  unfold higherOffPhysicalSigned higherOffPhysicalRankSigned
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨hShared,hPriv⟩ := higher_off_physical_job_pair_eq root x i
  simp only [hShared,hPriv]
  rw [higher_off_actual_typed_slot_bit hi hg hos x 0 k hCap hOpen (root i) (rim i) (hP i) (hF i),
      higher_off_actual_typed_slot_bit hi hg hos x i.succ k hCap hOpen (root i) (rim i) (hP i) (hF i)]

#print axioms higher_off_native_rank_score_of_timed
end
end JSP960.TrueFourCycle
