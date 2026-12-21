module

public import TrueFourCycleHigherOffNativeJobChronology
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- Close both analytic fields of the low-clock involution from native job
exchange. Full action lists are used for excess; answer bits are used for sign. -/
theorem higher_off_native_low_fields {Root : Type*}
    {g : Graph} {os : List Offer} {B s : ℕ} (hi : ∀ U∈os,Eligible g U)
    (root : Fin s→Call Root g os B) (k : ℕ) (seen : Finset ℕ) (seed : Finset Edge)
    (hRoot : ∀ i,coversFocus seen (physicalCall (root i)).focus)
    (x : OfferType os×Fin (s+1)→ℝ) (j : Fin s)
    (σ : Offer→Equiv.Perm (Fin (s+1)))
    (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : seed⊆within seen g.toFinset)
    (hCap : higherOffTerminalClockGate k x) (hOpen : ∀ i,x i<1) :
    let P := actualPresentation Root g os B hi
    let y := x ∘ higherOffKeywisePerm σ
    let run (z : OfferType os×Fin (s+1)→ℝ) (i : Fin (s+s)) :=
      let J := higherOffPhysicalJob root z i
      timed J.get P.catalog P.next k J.root J.cutoff
    let E z := (extraSnapshot P seed seen (mixedTrace P k (higherOffPhysicalJobs root z))).card
    let S z := ∏ i : Fin s,
      (bit (run z (higherOffSharedJob i)).2 - bit (run z (higherOffPrivateJob i)).2)
    run y (higherOffSharedJob j)=run x (higherOffPrivateJob j) →
    run y (higherOffPrivateJob j)=run x (higherOffSharedJob j) →
    (∀ i : Fin s,i≠j →
      run y (higherOffSharedJob i)=run x (higherOffSharedJob i) ∧
      run y (higherOffPrivateJob i)=run x (higherOffPrivateJob i)) →
    higherOffTerminalClockGate k y ∧ (∀ i,y i<1) ∧ E y=E x ∧ S y = -S x := by
  intro P y run E S h₀ h₁ hOther
  refine ⟨higher_off_clock_gate_keywise_forward σ x k hCap,fun i=>hOpen _,?_,?_⟩
  · exact higher_off_native_physical_jobs_excess_invariant hi root k seen seed hRoot x y j
      hHost hCanon hSeed (congrArg Prod.fst h₀) (congrArg Prod.fst h₁)
      (fun i h => ⟨congrArg Prod.fst (hOther i h).1,congrArg Prod.fst (hOther i h).2⟩)
  · have hh := higher_off_actual_exchange_changes_sign Finset.univ j (Finset.mem_univ j)
      (fun i=>bit (run x (higherOffSharedJob i)).2)
      (fun i=>bit (run x (higherOffPrivateJob i)).2)
      (fun i=>bit (run y (higherOffSharedJob i)).2)
      (fun i=>bit (run y (higherOffPrivateJob i)).2)
      ⟨congrArg (fun p=>bit p.2) h₀,congrArg (fun p=>bit p.2) h₁⟩
      (fun i _ h=>⟨congrArg (fun p=>bit p.2) (hOther i h).1,
        congrArg (fun p=>bit p.2) (hOther i h).2⟩)
    simpa [higherOffActiveDifference,S] using hh

#print axioms higher_off_native_low_fields
end
end JSP960.TrueFourCycle
