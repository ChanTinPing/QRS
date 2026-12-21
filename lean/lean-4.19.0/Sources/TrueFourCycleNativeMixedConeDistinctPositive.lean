module

public import TrueFourCycleNativeMixedConeCutBlocks
public import TrueFourCycleNativeConeDistinctPortfolio
@[expose] public section

/-! Literal accepted-cut graph and mixed clock arrays: the old
payments are positive coarse assays on the very same stopped tape.
No assumption of a true completed clean tape is used. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation InvocationProgram
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

set_option maxHeartbeats 2400000 in
theorem actual_mixed_stopped_cone_has_distinct_positive_old_assays_and_unread_late_ports
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hLength : 2≤L)
    (τ : Fin L→Offer) (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    (D : ℕ) (J : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (mode : Fin J.length→Option Bool) (seen : Finset ℕ) (seed : Finset Edge)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hCore : ∀ T∈os,faceEdges T⊆seed → ∃ j,τ j=T)
    (hCore' : ∀ j,faceEdges (τ j)⊆seed)
    (hR : ∀ j : Fin J.length,(physicalCall J[j.val].root).focus⊆seed)
    (hModes : ∀ j : Fin J.length,
      (physicalCall J[j.val].root).focus⊆{coneInitialPort v vs (mode j)})
    (hRaw : ∀ j : Fin J.length, ¬RawReach J[j.val].get catalog nextCall D
      J[j.val].root J[j.val].cutoff)
    (xs : List (Action (Call Root g os B) (Address Root g os B)))
    (hPref : xs<+:mixedTrace (actualPresentation Root g os B hinit) D J)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen xs=∅) :
    let dir := fun j=>(mode j).getD false
    ∃ (W old skipped : Finset (Fin L)) (pick : old→Fin J.length) (mark : old→Fin L),
      old⊆W ∧ W\old⊆skipped ∧ skipped.card≤9*J.length+2 ∧
      (∀ i,mark i∈W) ∧ Function.Injective (fun i=>τ (mark i)) ∧
      (∀ i : old,∃ c o, o.2.val=τ (mark i) ∧ (physicalCall c).parent=some (τ i.val) ∧
        (physicalCall c).focus=coneIncomingCharge v vs (dir (pick i)) i.val ∧
        let job := J[(pick i).val]
        Action.invoke c o∈cutMixedJobBlocks (actualPresentation Root g os B hinit)
          D J xs.length (pick i) ∧
        (timed job.get catalog nextCall D c (job.get o)).1⊆xs ∧
          (timed job.get catalog nextCall D c (job.get o)).2=true) ∧
      (∀ i j : old,i≠j → Disjoint (coneIncomingCharge v vs (dir (pick i)) i.val)
        (coneIncomingCharge v vs (dir (pick j)) j.val)) ∧
      (∀ i : Fin L,i∉W → i∉skipped →
        ∀ c o,Action.read c o∈xs → (o : Address Root g os B).2.val≠τ i) ∧
      (∀ i : Fin L,i∉W → i∉skipped → ∀ b : Bool,
        ∀ a∈coneIncomingCharge v vs b i,∀ T∈os,a∈faceEdges T → ¬faceEdges T⊆seed →
          ∀ c o,Action.read c o∈xs → (o : Address Root g os B).2.val≠T) := by
  classical
  intro dir
  let P := actualPresentation Root g os B hinit
  let roots : Set (Call Root g os B) := Set.range (fun j : Fin J.length=>J[j.val].root)
  have hSeen (j : Fin J.length) : coversFocus seen (P.data J[j.val].root).focus := by
    intro e he
    have he' : e∈within seen g.toFinset := hAll.symm ▸ hR j he
    exact (Finset.mem_filter.mp he').2
  have hR' (job : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hj : job∈J) :
      job.root∈roots ∧ coversFocus seen (P.data job.root).focus := by
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hj
    let j : Fin J.length := ⟨i,hi⟩
    exact ⟨⟨j,congrArg MixedJob.root he⟩,he ▸ hSeen j⟩
  have hCopy := hPref
  obtain ⟨tail,hTail⟩ := hCopy
  have hCh := (hTail ▸ mixedTrace_chronology P D J seen (fun job hj=>(hR' job hj).2)).prefix P
  have hCa := (hTail ▸ mixedTrace_causal P D J (roots,∅) (fun job hj=>(hR' job hj).1)).prefix
  obtain ⟨hCover,hPrefix,hLocalCh,hLocalCa⟩ := actual_mixed_prefix_cut_blocks P D J hPref seen hSeen
  let parts := cutMixedJobBlocks P D J xs.length
  have hParts (j : Fin J.length) : parts j⊆xs := fun a ha=>(hCover a).mpr ⟨j,ha⟩
  have hHost : ∀ T∈os,faceEdges T⊆g.toFinset := fun T hT e he=>
    List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  have hRoot : ∀ c∈roots,(P.data c).focus⊆seed := by
    rintro c ⟨j,rfl⟩
    exact hR j
  have hInj (j : Fin J.length) : ∀ a∈P.catalog J[j.val].root,∀ b∈P.catalog J[j.val].root,
      P.kind a=P.kind b→a=b := by
    intro a ha b hb he
    exact Prod.ext ((catalog_mem.mp ha).1.trans (catalog_mem.mp hb).1.symm) (Subtype.ext he)
  obtain ⟨W,old,skipped,pick,mark,hW,hS,hCount,hMarkW,hMarkInj,hInv,hDisj,hNamed,hLate⟩ :=
    actual_clean_open_cone_distinct_old_late_portfolio P hHost v vs hv hLength τ hτ hCh hCa hCanon hAll
      hRoot hCore hCore' os.toFinset (fun _=>List.mem_toFinset) hClean
      parts (fun j=>J[j.val].root) hParts hR hLocalCa hLocalCh (fun c o ho=>(hCover _).mp ho)
      mode hModes hInj
  refine ⟨W,old,skipped,pick,mark,hW,hS,by simpa using hCount,hMarkW,hMarkInj,?_,hDisj,hNamed,hLate⟩
  intro i
  obtain ⟨c,o,ho,hKind,hPar,hForce⟩ := hInv i
  obtain ⟨pre,post,hAt,hPre⟩ := oldPrefix_membership_extracts_entire_preceding_assay
    (hPrefix (pick i)) ho
  let job := J[(pick i).val]
  have hPay := actual_timed_positional_captured_prefix job.get catalog nextCall D job.root job.cutoff
    (hRaw (pick i)) hAt
  exact ⟨c,o,hKind,hPar,hForce,ho,fun a ha=>hParts (pick i) (hPre (hPay.2 ha)),hPay.1⟩

end
end JSP960.TrueFourCycle

