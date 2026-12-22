module

public import CriticalQuerySeededReferenceExactEdges
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def seededUnorder (E : Finset (V×V)) : Finset (Finset V) := E.image (fun e=>{e.1,e.2})

set_option maxHeartbeats 1000000 in
theorem seeded_reference_ordinal_parent_decode (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R)
    (hND : roots.Nodup) (T W : ℕ) (hW : R.card≤W+2) (x : Finset V→Bool) (i : ℕ) (d : V) :
    let gate := seededReferenceCapGate (V:=V) T
    let s := seededReferenceState R roots gate x i
    let L := seededReferenceDiscovery R roots gate x i
    let h := referenceGraphHistory (seededReferenceCountStep R roots gate W) i x
    let D := nativePGWFrame roots.length W h
    D.known=L.length ∧ D.processed=s.processed.card ∧
      (∀ e∈D.parentPairs,e.1<L.length∧e.2<L.length) ∧
      seededUnorder (forestPlantedMapPairs L d D.parentPairs)=seededReferenceParentSet R roots gate x i := by
  dsimp only
  induction i with
  | zero =>
    simp [nativePGWFrame,forestPlantedOrdinalDecode,ForestPlantedOrdinalFrame.empty,referenceGraphHistory,
      seededReferenceState,seededReferenceTime,AnchoredExposure.run,seededReferenceStart,seededReferenceDiscovery,
      seededReferenceParentSet,seededUnorder,forestPlantedMapPairs]
  | succ i ih =>
    let g := seededReferenceCapGate (V:=V) T
    let s := seededReferenceState R roots g x i
    let t := seededReferenceState R roots g x (i+1)
    let L := seededReferenceDiscovery R roots g x i
    let L' := seededReferenceDiscovery R roots g x (i+1)
    let h := referenceGraphHistory (seededReferenceCountStep R roots g W) i x
    let z := seededReferenceCountStep R roots g W i x
    let D := nativePGWFrame roots.length W h
    let D' := nativePGWFrame roots.length W (z::h)
    have hStep : D'=D.step (z.map Fin.val) := native_pgw_frame_cons roots.length W h z
    change D.known=L.length ∧ D.processed=s.processed.card ∧
      (∀ e∈D.parentPairs,e.1<L.length∧e.2<L.length) ∧
      seededUnorder (forestPlantedMapPairs L d D.parentPairs)=seededReferenceParentSet R roots g x i at ih
    obtain ⟨hKnown,hProc,hI,hPar⟩ := ih
    change D'.known=L'.length ∧ D'.processed=t.processed.card ∧
      (∀ e∈D'.parentPairs,e.1<L'.length∧e.2<L'.length) ∧
      seededUnorder (forestPlantedMapPairs L' d D'.parentPairs)=seededReferenceParentSet R roots g x (i+1)
    have hs := seededReferenceState_clean R roots hRoots hND g x i
    have hDisc := seeded_reference_discovery_invariant R roots hRoots hND g x i
    by_cases hRun : g s ∧ s.queue≠[]
    · obtain ⟨v,Q,hQ⟩ := List.exists_cons_of_ne_nil hRun.2
      let B := seededReferenceNewborn R x s v
      have hBt : B.toFinset=(R\s.found).filter (fun u=>x {v,u}=true) := by
        apply reference_row_ordinary_candidate
        change v∈(seededReferenceState R roots g x i).found
        rw [hs.all,hQ]
        simp
      have hBN : B.Nodup := (refFIFO_batch_finish_clean R x s hs v Q hQ).2.2.2.2
      have hBlen : B.length=((R\s.found).filter (fun u=>x {v,u}=true)).card := by
        rw [←hBt,List.toFinset_card_of_nodup hBN]
      have hB : B.length≤W+2 := hBlen.trans_le ((card_le_card ((filter_subset _ _).trans sdiff_subset)).trans hW)
      have hZ : z=some ⟨B.length,hB.trans_lt (Nat.lt_succ_self _)⟩ := by
        change (if g s then physicalReferenceIntegerCount R W s x else none)=_
        rw [ite_eq_left hRun.1]
        simp only [physicalReferenceIntegerCount,hQ,List.head?_cons,Option.map_some]
        apply congrArg some
        apply Fin.ext
        change min (W+2) ((R\s.found).filter (fun u=>x {v,u}=true)).card=B.length
        rw [←hBlen,min_eq_right hB]
      have hL : L'=L++B := by
        unfold L' seededReferenceDiscovery
        change L++(if g s then match s.queue with | []=>[] | v::_=>seededReferenceNewborn R x s v else [])=_
        simp [hRun.1,hQ,B]
      have ht : t=⟨s.found∪B.toFinset,Q++B,none,insert v s.processed⟩ :=
        seeded_reference_pop_full R roots hRoots hND g x i v Q hRun.1 hQ
      have hNo : v∉s.processed := fun he=>disjoint_left.mp hs.disjoint he (by simp [s,hQ])
      have hCard : t.processed.card=s.processed.card+1 := by rw [ht]; exact card_insert_of_notMem hNo
      have hHead : L.drop D.processed=v::Q := by
        rw [hProc]
        exact hDisc.2.2.1.trans hQ
      obtain ⟨hLt,hV⟩ := forest_planted_label_at_queue_head L d v D.processed Q hHead
      rw [hZ] at hStep
      rw [hStep,hL]
      dsimp only [Option.map_some,ForestPlantedOrdinalFrame.step]
      have hRow := forest_planted_ordinal_parent_row L B d v D.processed hLt hV
      refine ⟨by rw [List.length_append,hKnown],by rw [hProc,hCard],?_,?_⟩
      · intro e he
        rw [List.length_append]
        rcases mem_union.mp he with he|he
        · obtain ⟨ha,hb⟩ := hI e he
          omega
        · obtain ⟨j,hj,rfl⟩ := mem_image.mp he
          have hj' := mem_range.mp hj
          dsimp only
          omega
      · have hEq (E F : Finset (ℕ×ℕ)) : forestPlantedMapPairs (L++B) d (E∪F)=
            forestPlantedMapPairs (L++B) d E∪forestPlantedMapPairs (L++B) d F := image_union _ _
        erw [hEq,forest_planted_ordinal_extend_old L B d D.parentPairs hI,hKnown,hRow]
        unfold seededUnorder
        rw [image_union]
        change seededUnorder (forestPlantedMapPairs L d D.parentPairs)∪
          (forestPlantedPhysicalParentRow v B.toFinset).image (fun e=>{e.1,e.2})=_
        rw [hPar,seededReferenceParentSet]
        change _=seededReferenceParentSet R roots g x i∪(if g s then
          match s.queue with | []=>∅ | v::_=>(seededReferenceNewborn R x s v).toFinset.image (fun u=>{v,u}) else ∅)
        simp [hRun.1,hQ,B,forestPlantedPhysicalParentRow,image_image,Function.comp_def]
    · have ht : t=s := by
        unfold t
        rw [seededReferenceState_next]
        exact congrArg (fun j=>(seededReferenceFIFO R).run x j s)
          (ite_eq_right hRun : seededReferenceAdvance R g s=0)
      have hOff : (if g s then match s.queue with | []=>[] | v::_=>seededReferenceNewborn R x s v else [])=[] := by
        by_cases hg : g s
        · have he : s.queue=[] := not_not.mp (fun hn=>hRun ⟨hg,hn⟩)
          simp [hg,he]
        · simp [hg]
      have hL : L'=L := by
        unfold L' seededReferenceDiscovery
        change L++(if g s then match s.queue with | []=>[] | v::_=>seededReferenceNewborn R x s v else [])=_
        rw [hOff,List.append_nil]
      have hZ : z=none := by
        by_cases hg : g s
        · have he : s.queue=[] := not_not.mp (fun hn=>hRun ⟨hg,hn⟩)
          change (if g s then physicalReferenceIntegerCount R W s x else none)=_
          simp [hg,he,physicalReferenceIntegerCount]
        · exact ite_eq_right hg
      have hE : seededReferenceParentSet R roots g x (i+1)=seededReferenceParentSet R roots g x i := by
        change seededReferenceParentSet R roots g x i∪(if g s then
          match s.queue with | []=>∅ | v::_=>(seededReferenceNewborn R x s v).toFinset.image (fun u=>{v,u}) else ∅)=_
        by_cases hg : g s
        · have he : s.queue=[] := not_not.mp (fun hn=>hRun ⟨hg,hn⟩)
          simp [hg,he]
        · simp only [ite_eq_right hg,union_empty]
      rw [hZ] at hStep
      simpa only [hStep,Option.map_none,ForestPlantedOrdinalFrame.step,ht,hL,hE] using ⟨hKnown,hProc,hI,hPar⟩

#print axioms seeded_reference_ordinal_parent_decode
end
end JSP960.CriticalQuery.FixedSample
