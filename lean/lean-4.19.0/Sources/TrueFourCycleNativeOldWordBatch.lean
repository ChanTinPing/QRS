module

public import TrueFourCycleNativeActualMixedWordCut
public import TrueFourCycleNativeFreshRowCalibration
@[expose] public section

/-! Keep the old frontier read and every actual incoming paid
invocation in the same chosen job. The physical priority used when
pricing the old prefix is therefore the very clock at that invocation,
even if other ledgers encountered related words. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation InvocationProgram
open scoped List
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 2700000 in
theorem actual_mixed_word_cut_keeps_same_job_incoming_types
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
    (word : List (OfferType (trimOffers os ban))) :
    ∃ b≤word.length,
      (0<b → ∃ (j : Fin Js.length) (d : Call Root g os B) (last : Address Root g os B),
        let job := Js[j.val]
        let part := cutMixedJobBlocks (actualPresentation Root g os B hinit) D Js old.length j
        Action.read d last∈part ∧ ∃ hlast : last.2.val∉ban,
          logicalSeedPort seed ban last=some e ∧
          addressGateWord (logicalPrivateAddress ban e last hlast)=word.take b ∧
          ∀ i : ℕ, i+1<b → ∃ (c : Call Root g os B) (o : Address Root g os B),
          Action.invoke c o∈part ∧ ∃ ho : o.2.val∉ban,
          logicalSeedPort seed ban o=some e ∧
          addressGateWord (logicalPrivateAddress ban e o ho)=word.take (i+1) ∧
          privateCallWord ban o.1=word.take i ∧
          (timed job.get catalog nextCall D c (job.get o)).1⊆part ∧
          (timed job.get catalog nextCall D c (job.get o)).2=true) ∧
      (∀ i : ℕ, b < i → i ≤ word.length →
        ¬OldPrivateReadWord seed ban e old (word.take (b+1)) ∧ word.take (b+1)<+:word.take i) ∧
      (((Finset.range (word.length+1)).filter (fun i => ¬ (i + 1 < b) ∧ ¬ (b < i))).card≤2) := by
  classical
  let P := actualPresentation Root g os B hinit
  let roots := Set.range (fun j : Fin Js.length=>Js[j.val].root)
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
  obtain ⟨b,hB,hReadCut,_⟩ := old_private_word_cut_initial_segment seed ban e roots old hCa
    hRoot hRead hOldCap word
  obtain ⟨hAt,hPref,hLocalCh,hLocalCa⟩ := actual_mixed_prefix_cut_blocks P D Js hOld seen
    (fun j=>hSeen _ (List.getElem_mem j.isLt))
  let part := cutMixedJobBlocks P D Js old.length
  refine ⟨b,hB,?_,?_,?_⟩
  · intro hb
    obtain ⟨c,o,ho,hOff,hE,hWord⟩ := (hReadCut b hb hB).mpr le_rfl
    obtain ⟨j,hj⟩ := (hAt _).mp ho
    refine ⟨j,c,o,hj,hOff,hE,hWord,?_⟩
    intro i hi
    have hReadLocal : ∀ c o,Action.read c o∈part j → o.1=c := fun c o h=>
      (catalog_mem.mp ((hLocalCh j).read_focus_known_at_end P h).1).1
    have hCapLocal : ∀ c o,Action.invoke c o∈part j → c.history.back.length<B :=
      fun c o h=>hOldCap c o ((hAt _).mpr ⟨j,h⟩)
    have hN : word.take (i+1)≠[] := by
      intro hNil
      have hL := congrArg List.length hNil
      simp [List.length_take,Nat.min_eq_left (show i+1≤word.length from by omega)] at hL
    have hP : word.take (i+1)<+:addressGateWord (logicalPrivateAddress ban e o hOff) := by
      rw [hWord]
      simpa only [List.take_take,min_eq_left (show i+1≤b from by omega)] using
        (List.take_prefix (i+1) (word.take b))
    have hL : (word.take (i+1)).length<(addressGateWord (logicalPrivateAddress ban e o hOff)).length := by
      rw [hWord,List.length_take,List.length_take,Nat.min_eq_left hB,
        Nat.min_eq_left (show i+1≤word.length from by omega)]
      exact hi
    let job := Js[j.val]
    have hCut : OldPrivateInvokeWord seed ban e (part j) (word.take (i+1)) :=
      proper_private_history_prefix_was_invoked_in_same_attachment seed ban {job.root}
        (part j) (hLocalCa j)
        (fun d hd=>(Set.mem_singleton_iff.mp hd).symm ▸ (hRoots _ (List.getElem_mem j.isLt)).2)
        hReadLocal hCapLocal c o hj hOff e hE _ hN hP hL
    obtain ⟨c',o',hO',hOff',hE',hW'⟩ := hCut
    obtain ⟨pre,post,hAt',hB'⟩ := oldPrefix_membership_extracts_entire_preceding_assay (hPref j) hO'
    have hPay := actual_timed_positional_captured_prefix job.get catalog nextCall D job.root job.cutoff (hRaw j) hAt'
    have hW0 := exact_private_word_just_before_eager_read ban e o' hOff' word (i+1) (by omega) (by omega) hW'
    exact ⟨c',o',hO',hOff',hE',hW',by simpa only [Nat.add_sub_cancel] using hW0,
      fun _ h=>hB' (hPay.2 h),hPay.1⟩
  · intro i hi hLen
    have hIdx : b+1≤word.length := by omega
    refine ⟨fun h=>by have := (hReadCut (b+1) (by omega) hIdx).mp h; omega,?_⟩
    have hbi : b + 1 ≤ i := by omega
    simpa only [List.take_take,min_eq_left hbi] using
      (List.take_prefix (b+1) (word.take i))
  · have hSubset : ((Finset.range (word.length+1)).filter (fun i => ¬ (i + 1 < b) ∧ ¬ (b < i)))
        ⊆ ({b-1,b} : Finset ℕ) := by
      intro i hi
      have hb := (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hSubset).trans ((Finset.card_insert_le _ _).trans (by simp))

end
end JSP960.TrueFourCycle


