module

public import CriticalQueryActualLateOrderedOrdinalRowEdges
public import CriticalQueryActualLateReferenceGraphMarked
public import CriticalQueryReferenceFIFOClosure
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
def referenceRosterGraph (R : Finset V) (x : Finset V→Bool) : SimpleGraph V where
  Adj a b := a∈R ∧ b∈R ∧ a≠b ∧ x {a,b}=true
  symm := by
    constructor
    intro a b hab
    exact ⟨hab.2.1,hab.1,hab.2.2.1.symm,(congrArg x (pair_comm b a)).trans hab.2.2.2⟩
  loopless := ⟨fun _ h=>h.2.2.1 rfl⟩

instance instDecidableAdjReferenceRosterGraph (R : Finset V) (x : Finset V→Bool) :
    DecidableRel (referenceRosterGraph R x).Adj :=
  fun _ _=>inferInstanceAs (Decidable (_∈R ∧ _∈R ∧ _≠_ ∧ x {_,_}=true))

omit [Fintype V] in
/-- Convert the reference Boolean tape exactly to a simple graph, ignoring
all coordinates that are not two distinct labels of the roster. -/
theorem reference_roster_graph_no_triangle (R : Finset V) (x : Finset V→Bool)
    (hTF : erTriangleFree R x) : NoTriangle (referenceRosterGraph R x) := by
  intro a b c ha hb hc
  obtain ⟨haR,hbR,hab,hx1⟩:=ha
  obtain ⟨_,hcR,hac,hx2⟩:=hb
  obtain ⟨_,_,hbc,hx3⟩:=hc
  have hT : ({a,b,c} : Finset V)∈triangleRoster R := mem_powersetCard.mpr
    ⟨by simp [insert_subset,haR,hbR,hcR],by simp [hab,hac,hbc]⟩
  apply hTF _ hT
  intro e he
  obtain ⟨u,v,huv,rfl⟩:=card_eq_two.mp (mem_powersetCard.mp he).2
  have hU := (mem_powersetCard.mp he).1 (mem_insert_self u {v})
  have hV := (mem_powersetCard.mp he).1 (mem_insert_of_mem (mem_singleton_self v))
  simp only [mem_insert,mem_singleton] at hU hV
  rcases hU with rfl|rfl|rfl <;> rcases hV with rfl|rfl|rfl
  all_goals first | exact (huv rfl).elim | assumption | rwa [pair_comm]

omit [Fintype V] in
def refMacroLiveState (R : Finset V) (x : Finset V→Bool) (i : ℕ) : LiveState V :=
  let s := referenceActionState R (fun _=>True) x i
  ⟨⟨0,s.queue,[]⟩,s.processed,R\s.found,∅⟩

omit [Fintype V] in
theorem ref_macro_live_state_known (R : Finset V) (x : Finset V→Bool) (i : ℕ) :
    knownRetained (refMacroLiveState R x i)=(referenceActionState R (fun _=>True) x i).found := by
  simpa [knownRetained,oldActive,active,refMacroLiveState] using
    (referenceActionState_clean R (fun _=>True) x i).all.symm

omit [Fintype V] in
theorem ref_macro_live_state_invariant (R : Finset V) (x : Finset V→Bool) (i : ℕ) :
    liveInvariant (referenceRosterGraph R x) R (refMacroLiveState R x i) := by
  let s := referenceActionState R (fun _=>True) x i
  let C := refMacroLiveState R x i
  have hC := referenceActionState_clean R (fun _=>True) x i
  have hAl : s.found=s.processed∪s.queue.toFinset := hC.all
  have hR : s.found⊆R := hC.found
  have hQ : s.queue.toFinset⊆s.found := by rw [hAl]; exact subset_union_right
  have hP : s.processed⊆s.found := by rw [hAl]; exact subset_union_left
  have hE : RefFIFOEdgeInvariant R x s :=
    referenceFIFO_run_edgeInvariant R R.toList (R.card+1) (referenceActionTime R (fun _=>True) x i)
      x refFIFOStart refFIFO_start_inventory (refFIFO_start_edges R x)
  have hAct : active C.queue=s.queue := by simp [C,refMacroLiveState,active,s]
  refine ⟨hAct.symm ▸ hC.nodup,?_,?_,?_,?_,?_,?_,by simp [refMacroLiveState]⟩
  · change (active C.queue).toFinset⊆R
    rw [hAct]; exact hQ.trans hR
  · change Disjoint (active C.queue).toFinset (R\s.found)
    rw [hAct]; exact disjoint_left.mpr (fun u hu hv=>(mem_sdiff.mp hv).2 (hQ hu))
  · change Disjoint (active C.queue).toFinset s.processed
    rw [hAct]; exact hC.disjoint.symm
  · exact disjoint_left.mpr (fun u hu hv=>(mem_sdiff.mp hv).2 (hP hu))
  · change R⊆s.processed∪(active C.queue).toFinset ∪ (R\s.found)
    rw [hAct,←hAl]
    intro u hu
    by_cases hf : u∈s.found
    · exact mem_union_left _ hf
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hu,hf⟩)
  · intro v hv u hu hAdj
    have he : u∈R\s.found := (mem_inter.mp hu).2
    exact (mem_sdiff.mp he).2 (hE.1 v hv u (mem_sdiff.mp he).1 hAdj.2.2.1.symm hAdj.2.2.2)

omit [Fintype V] in
theorem ref_macro_root_only (R : Finset V) (x : Finset V→Bool) (i : ℕ) (hi : i<R.card)
    (hQ : (referenceActionState R (fun _=>True) x i).queue=[]) :
    ∃ z∈R\(referenceActionState R (fun _=>True) x i).found, refMacroBirth R x i=[z] := by
  let s := referenceActionState R (fun _=>True) x i
  let t := referenceActionState R (fun _=>True) x (i+1)
  let b := refMacroBirth R x i
  have hP := (ordinary_reference_processed_le_actions R x i).trans_lt hi
  change s.queue=[] at hQ
  have hN : t=(referenceFIFO R R.toList (R.card+1)).run x (referencePreRowTime s) s := by
    rw [show t=(referenceFullFIFO R).run x (referenceActionAdvance R (fun _=>True) s) s from
      referenceActionState_next R (fun _=>True) x i]
    simp [referenceActionAdvance,referencePreRowTime,show (fun _ : RefFIFOState V=>True) s ∧ s.processed.card<R.card from ⟨trivial,hP⟩,hQ,referenceFullFIFO]
  have hB := (ref_macro_row_decomposition R x i hi).1
  change t.queue=s.queue.tail++b at hB
  rw [hQ,List.tail_nil,List.nil_append] at hB
  have hh := (refFIFO_prep_queue R x s (referenceActionState_clean R (fun _=>True) x i) hP).2.2.1
  rw [←hN,hB,hQ] at hh
  norm_num at hh
  obtain ⟨z,hz⟩:=List.length_eq_one_iff.mp (by exact_mod_cast hh)
  have hF : t.found=s.found∪b.toFinset := (ref_macro_row_decomposition R x i hi).2.1
  have hZ : z∈t.found := by rw [hF,hz]; simp
  have hn : z∉s.found := by
    intro hu
    have hd : Disjoint s.found b.toFinset := (ref_macro_row_decomposition R x i hi).2.2.2.1
    exact disjoint_left.mp hd hu (by simp [hz])
  exact ⟨z,mem_sdiff.mpr ⟨(referenceActionState_clean R (fun _=>True) x (i+1)).found hZ,hn⟩,hz⟩

omit [Fintype V] in
theorem ref_macro_pop_children_exact (R : Finset V) (x : Finset V→Bool) (i : ℕ) (hi : i<R.card)
    (v : V) (L : List V) (hv : (referenceActionState R (fun _=>True) x i).queue=v::L) :
    (refMacroBirth R x i).toFinset=
      children (referenceRosterGraph R x) v (refMacroLiveState R x i).unseen R := by
  let s := referenceActionState R (fun _=>True) x i
  let t := referenceActionState R (fun _=>True) x (i+1)
  let b := refMacroBirth R x i
  have hSt := ref_macro_row_decomposition R x i hi
  have hF := (referenceAction_pop_exact_birth_set R (fun _=>True) x i
    ⟨True.intro,(ordinary_reference_processed_le_actions R x i).trans_lt hi⟩ v L hv).1
  change t.found\s.found=(R\s.found).filter (fun u=>x {v,u}=true) at hF
  have hE : b.toFinset=t.found\s.found := by
    rw [hSt.2.1]
    ext u
    simp only [mem_sdiff,mem_union]
    exact ⟨fun hu=>⟨Or.inr hu,fun hv=>disjoint_left.mp hSt.2.2.2.1 hv hu⟩,
      fun hu=>hu.1.resolve_left hu.2⟩
  have hvF : v∈s.found := by rw [(referenceActionState_clean R (fun _=>True) x i).all,hv]; simp
  have hvR := (referenceActionState_clean R (fun _=>True) x i).found hvF
  change b.toFinset=R∩((R\s.found).filter (fun u=>(referenceRosterGraph R x).Adj v u))
  rw [hE,hF]
  ext u
  simp only [mem_filter,mem_inter,mem_sdiff]
  unfold referenceRosterGraph
  constructor
  · rintro ⟨⟨hu,hn⟩,hx⟩
    exact ⟨hu,⟨hu,hn⟩,hvR,hu,fun hh=>hn (hh.symm ▸ hvF),hx⟩
  · rintro ⟨_,hR,_,_,_,he⟩
    exact ⟨hR,he⟩

#print axioms reference_roster_graph_no_triangle
#print axioms ref_macro_live_state_invariant
#print axioms ref_macro_root_only
#print axioms ref_macro_pop_children_exact
end
end JSP960.CriticalQuery.FixedSample
