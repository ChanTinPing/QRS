module

public import CriticalQueryActualLateOrderedRecordedPath
public import CriticalQueryTrueResidualHole
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem ExactMarkedRecordedFIFO.forget_marks (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T F : LiveState V} {E : List (ExactBirthEvent V)}
    (h : ExactMarkedRecordedFIFO G S T E F) :
    ∃ a, TrueBFSRun G S T a F := by
  induction h with
  | nil => exact ⟨[],.nil _⟩
  | pop T F x old h born hn hb tape rest ih =>
    obtain ⟨a,hA⟩:=ih
    exact ⟨_,.cons _ _ _ _ a (.pop T x old h born hn hb) hA⟩
  | restart T F x h hx hd tape rest ih =>
    obtain ⟨a,hA⟩:=ih
    exact ⟨_,.cons _ _ _ _ a (.restart T x h hx hd) hA⟩

theorem ordered_sample_true_closed_hole (G : SimpleGraph V) [DecidableRel G.Adj]
    (P S : Finset V) (r W n : ℕ) (hr : r≤P.card) (hS : S∈P.powersetCard r)
    (hCap : ∀ x,(hostHits G x P).card≤W+2)
    (w : Path (IntegerAction W×OrderedArrival W V) n)
    (hw : 0<(orderedSampleTape G W S n (initCanonical P r hr)).mass w)
    (he : active (orderedForwardCursor G W n (initCanonical P r hr) w).state.queue=[]) :
    let F := orderedForwardCursor G W n (initCanonical P r hr) w
    F.state.unseen=P\(F.state.processed∪neighborUnion G P F.state.processed) ∧
      S∩F.state.unseen=S\F.state.processed ∧ F.quota=r-F.state.processed.card := by
  let T := initCanonical P r hr
  let F := orderedForwardCursor G W n T w
  have hSP := (mem_powersetCard.mp hS).1
  have hI : liveInvariant G S T.state := initial_invariant G P S hSP
  have hQ : T.quota=(S∩T.state.unseen).card := by
    change r=(S∩P).card
    rw [inter_eq_left.mpr hSP,(mem_powersetCard.mp hS).2]
  obtain ⟨hR,_,hQF⟩:=ordered_sample_true_recorded G S W n T hI hQ hCap w hw
  obtain ⟨_,hA⟩:=hR.forget_marks G S
  obtain ⟨hU,hRem,hN⟩:=trueFIFO_empty_closed_hole G P S hSP hA he
  exact ⟨hU,hRem,hQF.trans (hN.trans (by rw [(mem_powersetCard.mp hS).2]))⟩

/-- On nonempty queues return no full-graph readout. Once the queue is
empty, the whole graph of the one retained sample equals the exact
recorded prefix plus the residual graph in the unseen host hole. -/
theorem ordered_sample_joint_empty_graph_splice (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (r W n : ℕ) (hr : r≤P.card) (hTF : NoTriangle G)
    (hCap : ∀ x,(hostHits G x P).card≤W+2) :
    letI : DecidableEq (Option (Path (IntegerAction W×OrderedArrival W V) n × Finset (V×V))) :=
      Classical.decEq _
    let T := initCanonical P r hr
    let F := orderedForwardCursor G W n T
    mapLaw (orderedSampleJoint G T W n) (fun z=>
      if active (F z.2).state.queue=[] then some (z.2,literalInducedPairs G z.1) else none)=
    mapLaw (join (orderedTrueTape G W n T) (fun w=>
      retainedSliceLaw (F w).state.unseen (F w).quota (F w).valid)) (fun z=>
      if active (F z.1).state.queue=[] then some (z.1,
        exactTapeEdges (orderedExactRecording G W n T z.1)∪literalInducedPairs G z.2) else none) := by
  classical
  let : DecidableEq (Option (Path (IntegerAction W×OrderedArrival W V) n × Finset (V×V))) := Classical.decEq _
  let : DecidableEq (Path (IntegerAction W×OrderedArrival W V) n × Finset V) := Classical.decEq _
  let T := initCanonical P r hr
  let A := Path (IntegerAction W×OrderedArrival W V) n
  let F := orderedForwardCursor G W n T
  let Q := orderedSampleJoint G T W n
  let f : Finset V×A→Option (A×Finset (V×V)):=fun z=>
    if active (F z.2).state.queue=[] then some (z.2,literalInducedPairs G z.1) else none
  let g : A×Finset V→Option (A×Finset (V×V)):=fun z=>
    if active (F z.1).state.queue=[] then some (z.1,
      exactTapeEdges (orderedExactRecording G W n T z.1)∪literalInducedPairs G z.2) else none
  let s : Finset V×A→A×Finset V:=fun z=>(z.2,z.1∩(F z.2).state.unseen)
  have hC : ∀ x,(hostHits G x T.state.unseen).card≤W+2 := hCap
  have hJoint := ordered_sample_joint_true_tape_and_residual G T W n hC
  change mapLaw Q s=_ at hJoint
  change mapLaw Q f=_
  rw [←hJoint,map_comp_law]
  apply eqLaw_of_mass
  funext b
  unfold mapLaw pushMass
  dsimp only
  apply sum_congr rfl
  rintro ⟨S,w⟩ _
  by_cases hP : 0<Q.mass (S,w)
  · have hP' : 0<(retainedSliceLaw P r hr).mass S*(orderedSampleTape G W S n T).mass w:=hP
    have hPos := pos_of_mul_pos_left hP' ((orderedSampleTape G W S n T).nonneg _)
    have hS : S∈P.powersetCard r := by
      by_contra hn
      have hz : (retainedSliceLaw P r hr).mass S=0 := by unfold retainedSliceLaw; exact ite_eq_right hn
      exact hPos.ne' hz
    have hw := pos_of_mul_pos_right hP' ((retainedSliceLaw P r hr).nonneg _)
    have hSp : f (S,w)=g (s (S,w)) := by
      by_cases he : active (F w).state.queue=[]
      · simpa only [f,g,s,he,ite_true,Option.some.injEq,Prod.mk.injEq,true_and] using
          ordered_sample_true_graph_splice G P S r W n hr hS hTF hCap w hw he
      · simp [f,g,s,he]
    rw [hSp]
    rfl
  · have hz : Q.mass (S,w)=0:=le_antisymm (le_of_not_gt hP) (Q.nonneg _)
    simp [hz]

#print axioms ordered_sample_true_closed_hole
#print axioms ordered_sample_joint_empty_graph_splice
end
end JSP960.CriticalQuery.FixedSample
