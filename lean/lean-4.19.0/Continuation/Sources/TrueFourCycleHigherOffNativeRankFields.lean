module

public import TrueFourCycleHigherOffNativeRankTimedScore
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival.Timeline
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem higher_off_selected_native_rank_fields {Root : Type*}
    {g : Graph} {os : List Offer} {B s : ℕ} (hi : ∀ U∈os,Eligible g U)
    (S : Finset (Fin 4)) (label : Fin s ≃ S) (roots : Fin s→Call Root g os B)
    (dummy : Call Root g os B) (k : ℕ) (seen : Finset ℕ) (seed : Finset Edge)
    (hg : g.Nodup) (hos : os.Nodup) (rim : Fin s→Edge)
    (hP : ∀ i,(physicalCall (roots i)).parent=none)
    (hF : ∀ i,(physicalCall (roots i)).focus={rim i})
    (hR : ∀ i,coversFocus seen (physicalCall (roots i)).focus)
    (hH : ∀ U∈os,faceEdges U⊆g.toFinset)
    (hC : ∀ e∈g.toFinset,e.1<e.2) (hS : seed⊆within seen g.toFinset)
    (x : OfferType os×Fin (s+1)→ℝ) (i : Fin s)
    (hx : higherOffTerminalClockGate k x) (hu : ∀ j,x j<1) :
    let P := actualPresentation Root g os B hi
    let run (z : OfferType os×Fin (s+1)→ℝ) (j : Fin 4) (b : Bool) :=
      timed (higherOffSelectedGet Prod.snd z (if b then higherOffActiveSlot label j else 0))
        P.catalog P.next k (higherOffActiveRoot label roots dummy j) 1
    let tr (z : OfferType os×Fin (s+1)→ℝ) (j : Fin 4×Bool) := (run z j.1 j.2).1
    let pool := fun j => higherOffReadTable (fun o : Address Root g os B=>o.2.val) (tr x) j false ∪
      higherOffReadTable (fun o : Address Root g os B=>o.2.val) (tr x) j true
    higherOffLeastIsolated S pool=some (label i).val →
    let p := fun z => higherOffReplicaPlanFromTable (os:=os)
      (fun o : Address Root g os B=>o.2.val) S 0 (higherOffActiveSlot label) (tr z)
    let y := x ∘ p x
    let E z := (extraSnapshot P seed seen (mixedTrace P k (higherOffPhysicalJobs roots z))).card
    higherOffTerminalClockGate k y ∧ (∀ j,y j<1) ∧ E y=E x ∧ p y=p x ∧
      higherOffPhysicalRankSigned (g:=g) rim y = -higherOffPhysicalRankSigned (g:=g) rim x := by
  intro P run tr pool hPick p y E
  have hy : p x=higherOffKeywisePerm (fun U =>
      if U∈pool (label i).val then Equiv.swap 0 (higherOffActiveSlot label (label i).val)
      else Equiv.refl _) := by
    unfold p higherOffReplicaPlanFromTable
    change (match higherOffLeastIsolated S pool with
      | none => Equiv.refl _
      | some j => higherOffKeywisePerm (fun U =>
        if U∈pool j then Equiv.swap 0 (higherOffActiveSlot label j) else Equiv.refl _))=_
    rw [hPick]
  obtain ⟨h0,h1,hOther⟩ := higher_off_selected_actual_fin_replay hi S label roots dummy k x i hPick
  let σ (U : Offer) : Equiv.Perm (Fin (s+1)) :=
    if U∈pool (label i).val then Equiv.swap 0 (higherOffActiveSlot label (label i).val) else Equiv.refl _
  have hy' : y=x ∘ higherOffKeywisePerm σ := congrArg (fun (e : Equiv.Perm (OfferType os × Fin (s+1))) => x ∘ e) hy
  rw [show x ∘ p x = x ∘ higherOffKeywisePerm σ from hy'] at h0 h1 hOther
  obtain ⟨hb,hbu,hE,hSigned⟩ := higher_off_native_low_fields hi roots k seen seed hR x i σ
    hH hC hS hx hu h0 h1 hOther
  rw [←hy'] at hb hbu hE hSigned
  have hreplay : p y=p x :=
    higher_off_native_plan_recomputes (Prod.snd : Address Root g os B→OfferType os)
      x S 0 (higherOffActiveSlot label) P.catalog P.next k
      (higherOffActiveRoot label roots dummy) 1 (label i).val hPick
  refine ⟨hb,hbu,hE,hreplay,?_⟩
  rw [←higher_off_native_rank_score_of_timed hi roots k hg hos rim hP hF y hb hbu,
      ←higher_off_native_rank_score_of_timed hi roots k hg hos rim hP hF x hx hu]
  exact hSigned

#print axioms higher_off_selected_native_rank_fields
end
end JSP960.TrueFourCycle
