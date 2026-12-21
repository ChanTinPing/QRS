module

public import TrueFourCycleNonincidentOldPartition
public import TrueFourCycleFirstHitPreseenOne
public import TrueFourCycleNativePaidBirthLog
public import TrueFourCycleForwardPivotGate
public import Mathlib.Data.Fintype.Fin
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem native_nonincident_old_count_after_preseen
    {g : Graph} {os : List Offer} {d : ℕ} {label : Fin d≃OfferType os}
    {i : Fin d} {w : List (ForwardArm×Offer)}
    (W : NativeForwardWord os label i w)
    (hinit : ∀ T∈os,Eligible g T) (B k ξ : ℕ) (r : OfferType os×Bool→ℝ)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hOrder : StrictMono (fun j=>r (W.key j,false)))
    (hActual : W.namedActive g r)
    (hSmall : (W.extras B hinit k (faceVerts (label i).val) r).card≤ξ)
    (y : ℕ) (hy : y∉faceVerts (label i).val)
    (hReach : ∃ T∈w.map Prod.snd,y∈faceVerts T) :
    let P := actualPresentation Unit g os B hinit
    let seen := faceVerts (label i).val∪{y}
    (forwardOldJobs P 0 seen (W.actualNames B hinit k r)).card≤2*(ξ+2) := by
  classical
  intro P seen
  let pivot := (label i).val
  let seed := faceEdges pivot
  let jobs := W.actualNames B hinit k r
  let S := faceVerts pivot
  let get (j : Fin w.length) : Address Unit g os B→ℝ :=
    twoRawForwardGetter pivot r (W.world B hinit k r j)
  let J := mixedForwardNamedJob W.key (W.caller B hinit) get
  let cast : Fin jobs.length ≃ Fin w.length := finCongr List.length_ofFn
  have hJob (j : Fin jobs.length) : jobs.get j=J (cast j) := List.get_ofFn J j
  have hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
    fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  have hReady := W.actual_names_ready B hinit k r
  have hTrace := forward_paid_compilation_chronology P k S jobs hReady
  obtain ⟨T,hT,hyT⟩ := hReach
  have hNew := W.actual_paid_enrolled_contains_named_faces B hinit k r T hT hyT
  have hSeed := NativeForwardWord.actual_forward_seed_is_inside (label:=label) (i:=i) hinit
  have hEx := first_hit_preseen_one_increases_excess_two P hHost hTrace hCanon hSeed hy hNew
  have hSeed' : seed⊆within seen g.toFinset := by
    intro e he
    obtain ⟨heG,hL,hR⟩ := Finset.mem_filter.mp (hSeed he)
    exact Finset.mem_filter.mpr ⟨heG,Finset.mem_union_left _ hL,Finset.mem_union_left _ hR⟩
  have hReady' : ForwardJobsReady P seen jobs := ForwardJobsReady.mono P hReady Finset.subset_union_left
  have hOn : ∀ A∈jobs,enabled seed (P.kind A.offer)=true := by
    intro A hA
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hA
    change enabled (faceEdges pivot) (W.key j).val=true
    cases he : enabled (faceEdges pivot) (W.key j).val
    · exact (W.key_away j ((single_pivot_seed_disables_only_itself pivot (W.key j).val).mp he)).elim
    · rfl
  have hClock (j : Fin w.length) : get j (W.caller B hinit j,W.key j)=r (W.key j,false) :=
    twoRawForwardGetter_off_gate pivot r _ _ (W.key_away j)
  have hCommon : ∀ A∈jobs,∀ U∈jobs,∀ o,P.kind o=P.kind U.offer → A.get o=U.get U.offer := by
    intro A hA U hU o hE
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hA
    obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hU
    change o.2.val=(W.key l).val at hE
    change get j o=get l (W.caller B hinit l,W.key l)
    rw [show get j o=r (o.2,false) from twoRawForwardGetter_off_gate pivot r _ o
      (hE.symm ▸ W.key_away l),hClock l,Subtype.ext hE]
  have hChron : jobs.Pairwise (fun A U=>A.get A.offer<U.get U.offer) := by
    rw [List.pairwise_iff_get]
    intro a b h
    rw [hJob,hJob]
    change get (cast a) (W.caller B hinit (cast a),W.key (cast a)) <
      get (cast b) (W.caller B hinit (cast b),W.key (cast b))
    rw [hClock,hClock]
    exact hOrder h
  have hAct (j : Fin jobs.length) :
      ∃ q∈activeTaggedDeleteTrace (trueFlaggedMark (fun j=>(label j).val) i)
        (g.toFinset,g.toFinset) (twoClockOrder i (nativeForwardClock label r)),
        (label q.1).val=P.kind (jobs.get j).offer := by
    rw [hJob]
    exact hActual (cast j)
  have hb := actual_forward_old_jobs_card P k jobs hHost hCanon seen seed hSeed' hReady'
    hOn hChron hCommon (g.toFinset,g.toFinset) (twoClockOrder i (nativeForwardClock label r))
    (trueFlaggedMark (fun j=>(label j).val) i) (fun q=>(label q.1).val) (fun _ _=>rfl) hAct
  have hEq : (extraSnapshot P seed seen (forwardPaidCompilation P k jobs)).card =
      (W.extras B hinit k S r).card+2 := hEx
  rw [hEq] at hb
  exact (Finset.card_le_card (word_only_old_jobs_subset_paid P k jobs seen)).trans
    (hb.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hSmall _)))

theorem true_bits_card_eq_filter_length (bits : List Bool) :
    ((Finset.univ : Finset (Fin bits.length)).filter (fun j=>bits.get j=true)).card =
      (bits.filter id).length := by
  induction bits with
  | nil => simp
  | cons b bs ih =>
      refine (Fin.card_filter_univ_succ (n := bs.length) (fun j => (b::bs).get j=true)).trans ?_
      cases b <;> simpa using ih

/-- The exact old predicate used to encode the word has the same
cardinality as the chronological zero-fuel old set, not only ≤ it. -/
theorem actual_word_only_old_bit_count
    {g : Graph} {os : List Offer} {O C : Type*}
    (P : Presentation O C g os) (jobs : List (ForwardPaidJob O C)) (seen : Finset ℕ) :
    ((wordOldBits seen (timelineVisits P (forwardPaidCompilation P 0 jobs))).filter id).length =
      (forwardOldJobs P 0 seen jobs).card := by
  classical
  let bits := wordOldBits seen (timelineVisits P (forwardPaidCompilation P 0 jobs))
  have hl : jobs.length=bits.length := by
    simp [bits,word_old_bits_exact_length,word_only_exact_visits]
  let e : Fin jobs.length≃Fin bits.length := finCongr hl
  have hMap : (forwardOldJobs P 0 seen jobs).map e.toEmbedding =
      (Finset.univ : Finset (Fin bits.length)).filter (fun j=>bits.get j=true) := by
    ext j
    rw [Finset.mem_map,Finset.mem_filter]
    constructor
    · rintro ⟨i,hi,hij⟩
      change e i=j at hij
      subst j
      exact ⟨Finset.mem_univ _,(word_only_old_bit_at_index P jobs seen i).mpr hi⟩
    · rintro ⟨_,hj⟩
      let i := e.symm j
      refine ⟨i,(word_only_old_bit_at_index P jobs seen i).mp ?_,e.apply_symm_apply j⟩
      have h : bits.get (e i)=true := by simpa [i] using hj
      exact h
  change (bits.filter id).length=_
  rw [←true_bits_card_eq_filter_length,←hMap,Finset.card_map]

end
end JSP960.TrueFourCycle
