module

public import TrueFourCycleNativeLateOldEntireClockOrder
@[expose] public section

/-! A chain is a retained old endpoint word and has only one actual
phase. The extracted old payment times decrease in the recorded
depth ordering within each such chain. No ordering is inherited
between different phases; those clocks still need interleaving. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 7000000 in
theorem actual_old_paid_roster_inherits_chain_clock_order
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (D : ℕ) (hD : D≤B)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (j₀ : Fin Js.length)
    (prio : Fin Js.length→OfferType os→ℝ)
    (hPrio : ∀ j : Fin Js.length,Js[j.val].get=prio j∘Prod.snd)
    (hSeen : ∀ J∈Js,coversFocus seen (physicalCall J.root).focus)
    (hRoots : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[])
    (hRaw : ∀ j : Fin Js.length,¬RawReach Js[j.val].get catalog nextCall D
        Js[j.val].root Js[j.val].cutoff)
    (old : CatalogTape Root g os B)
    (hOld : old<+:mixedTrace (actualPresentation Root g os B hinit) D Js)
    (hCh : Chronology (actualPresentation Root g os B hinit) seen old)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen old=∅)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (M : Finset Edge) (w : Edge→List (OfferType (trimOffers os ban))) (tag : M→HostEdge g)
    (hReadWord : ∀ q : M,(w q.val).reverse≠[]→OldPrivateReadWord seed ban (tag q) old (w q.val).reverse) :
    let P := actualPresentation Root g os B hinit
    let hs : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
    let hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
      fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
    let L := hCh.birthLog P hHost hCanon hs
    let S := retainedInteriorRoster M w tag
    (∀ q∈M,RegisteredPortWord L ban q (w q)) →
    ∃ (chooseWord : S→M) (choosePos : S→ℕ) (choosePhase : M→Fin Js.length)
      (caller : S→Call Root g os B) (gate : S→Address Root g os B),
      (L.retainedBirths M).card≤S.card+2*M.card+M.card^2 ∧
      (∀ T U : S,T≠U→Disjoint (physicalCall (caller T)).focus (physicalCall (caller U)).focus) ∧
      (∀ T : S,(gate T).2.val=T.val.val ∧ (gate T).1=caller T) ∧
      (∀ T : S,
        let word := (w (chooseWord T).val).reverse
        choosePos T + 1 < word.length ∧ 0 < choosePos T ∧ word[choosePos T]?=some T.val ∧
          logicalSeedPort seed ban (gate T)=some (tag (chooseWord T)) ∧
          privateCallWord ban (gate T).1=word.take (choosePos T)) ∧
      (∀ T : S,
        let j := choosePhase (chooseWord T)
        let job := Js[j.val]
        let part := cutMixedJobBlocks P D Js old.length j
        Action.invoke (caller T) (gate T)∈part ∧
          (timed job.get catalog nextCall D (caller T) (job.get (gate T))).1⊆part ∧
          (timed job.get catalog nextCall D (caller T) (job.get (gate T))).2=true) ∧
      ∀ T U : S, chooseWord T=chooseWord U → choosePos T<choosePos U →
        prio (choosePhase (chooseWord U)) (gate U).2 < prio (choosePhase (chooseWord T)) (gate T).2 := by
  classical
  intro P hs hHost L S hW
  obtain ⟨own,pos,phase,caller,gate,hBudget,hDis,hType,hStem,hPaid⟩ :=
    actual_old_gates_of_read_prototypes_form_disjoint_paid_roster hinit seed seen ban D hD
      Js j₀ hSeen hRoots hRaw old hOld hCh hClean hCanon hAll hBan M w tag hReadWord hW
  refine ⟨own,pos,phase,caller,gate,hBudget,hDis,hType,hStem,hPaid,?_⟩
  intro T U hOwn hPos
  let j := phase (own U)
  have hBlock := (actual_mixed_prefix_cut_blocks P D Js hOld seen
    (fun j=>hSeen _ (List.getElem_mem j.isLt))).2.1 j
  have hI : Action.invoke (gate U).1 (gate U)∈(timed (prio j∘Prod.snd) catalog nextCall
      D Js[j.val].root Js[j.val].cutoff).1 := by
    rw [(hType U).2,←hPrio j]
    exact hBlock.subset (hPaid U).1
  have hH := actual_invoked_old_clock_below_all_private_history_clocks ban (prio j) D Js[j.val].root
    Js[j.val].cutoff hD (hRoots _ (List.getElem_mem j.isLt)).2 (gate U) hI
  have hRead : T.val ∈ privateCallWord ban (gate U).1 := by
    rw [(hStem U).2.2.2.2]
    have hPosT : ((w (own U).val).reverse.take (pos U))[pos T]?=some T.val := by
      rw [List.getElem?_take_of_lt hPos,←hOwn]
      exact (hStem T).2.2.1
    exact List.mem_of_getElem? hPosT
  have hkey : thinType ban T.val=(gate T).2 := Subtype.ext (hType T).1.symm
  have hV := hH T.val hRead
  rw [hkey] at hV
  rw [hOwn]
  exact hV

end
end JSP960.TrueFourCycle
