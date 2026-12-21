module

public import TrueFourCycleNativeLateOldWordReadEnd
public import TrueFourCycleNativeOldWordBatch
@[expose] public section

/-! All internal positions of a retained prototype ending in an
old read carry the real positive old assays in one and the same
phase. Only the fixed two boundary positions can be excluded by
the word-cut mechanism; no per-birth new phase choice is made. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation InvocationProgram
open scoped List
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 4400000 in
theorem retained_read_word_has_all_interior_positive_assays_in_one_actual_phase
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (e : HostEdge g)
    (D : ℕ) (hD : D≤B)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (hSeen : ∀ J∈Js,coversFocus seen (physicalCall J.root).focus)
    (hRoots : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[])
    (hRaw : ∀ j : Fin Js.length,¬RawReach Js[j.val].get catalog nextCall D
        Js[j.val].root Js[j.val].cutoff)
    (old : CatalogTape Root g os B)
    (hOld : old<+:mixedTrace (actualPresentation Root g os B hinit) D Js)
    (word : List (OfferType (trimOffers os ban))) (hNonempty : word≠[])
    (hEnd : OldPrivateReadWord seed ban e old word) :
    ∃ (j : Fin Js.length) (d : Call Root g os B) (last : Address Root g os B),
      let job := Js[j.val]
      let part := cutMixedJobBlocks (actualPresentation Root g os B hinit) D Js old.length j
      Action.read d last∈part ∧ ∃ hlast : last.2.val∉ban,
        logicalSeedPort seed ban last=some e ∧ addressGateWord (logicalPrivateAddress ban e last hlast)=word ∧
        ∀ i : ℕ,i+1<word.length→∃ (c : Call Root g os B) (o : Address Root g os B),
          Action.invoke c o∈part ∧ ∃ ho : o.2.val∉ban,
          logicalSeedPort seed ban o=some e ∧ addressGateWord (logicalPrivateAddress ban e o ho)=word.take (i+1) ∧
          privateCallWord ban o.1=word.take i ∧
          (timed job.get catalog nextCall D c (job.get o)).1⊆part ∧
          (timed job.get catalog nextCall D c (job.get o)).2=true := by
  classical
  let P := actualPresentation Root g os B hinit
  let roots := range (fun j : Fin Js.length=>Js[j.val].root)
  have hRoot (r : Call Root g os B) (hr : r∈roots) : r.history.back=[] := by
    obtain ⟨j,rfl⟩ := hr
    exact (hRoots _ (List.getElem_mem j.isLt)).2
  have hCh : Chronology P seen old := by
    obtain ⟨tail,hTail⟩ := hOld
    exact (hTail.symm ▸ mixedTrace_chronology P D Js seen hSeen).prefix P
  have hCa : Causal nextCall (roots,∅) old := by
    obtain ⟨tail,hTail⟩ := hOld
    apply (hTail.symm ▸ mixedTrace_causal P D Js (roots,∅) ?_).prefix
    intro J hJ
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hJ
    exact ⟨⟨i,hi⟩,congrArg MixedJob.root he⟩
  have hRead : ∀ c o,Action.read c o∈old → o.1=c := fun c o h=>
    (catalog_mem.mp (hCh.read_focus_known_at_end P h).1).1
  have hBlocks := actual_old_prefix_and_declared_markers_have_local_bounds hinit seed seen D Js
    hSeen hRoots old hOld []
  have hOldCap : ∀ c o,Action.invoke c o∈old → c.history.back.length<B := by
    intro c o h
    exact ((hBlocks old ⟨[],by simp⟩ c o h).2).trans_le hD
  obtain ⟨b,hB,hold,hFresh,_⟩ := actual_mixed_word_cut_keeps_same_job_incoming_types hinit seed seen
    ban e D hD Js hSeen hRoots hRaw old hOld word
  have hEq : b=word.length := by
    by_contra hn
    have hlt : b<word.length := lt_of_le_of_ne hB hn
    have hNo := (hFresh word.length hlt le_rfl).1
    obtain ⟨c,o,ho,hO,hE,hW⟩ := hEnd
    apply hNo
    refine private_history_prefix_was_read_in_same_attachment seed ban roots old hCa hRoot hRead hOldCap
      c o ho hO e hE (word.take (b+1)) ?_ ?_
    · intro he
      have hLen := congrArg List.length he
      simp only [List.length_take,min_eq_left (show b+1≤word.length from by omega),List.length_nil] at hLen
      omega
    · rw [hW]
      exact List.take_prefix _ _
  obtain ⟨j,d,last,ho,hL,hScope,hCode,hPaid⟩ := hold (by
    rw [hEq]
    exact List.length_pos_iff.mpr hNonempty)
  refine ⟨j,d,last,ho,hL,hScope,?_,?_⟩
  · simpa only [hEq,List.take_length] using hCode
  · simpa only [hEq] using hPaid

end
end JSP960.TrueFourCycle
