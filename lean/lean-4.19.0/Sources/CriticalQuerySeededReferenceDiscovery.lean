module

public import CriticalQuerySeededReferenceLedger
public import CriticalQueryActualLateNativeReferenceForestAtomPGWFrame
public import CriticalQueryTrueResidualForestNativeCorePlantedUniformPlacement
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def seededReferenceDiscovery (R : Finset V) (roots : List V) (gate : RefFIFOState V→Prop)
    (x : Finset V→Bool) : ℕ→List V
  | 0 => roots
  | i+1 =>
    let s := seededReferenceState R roots gate x i
    seededReferenceDiscovery R roots gate x i ++
      (if gate s then match s.queue with | []=>[] | v::_=>seededReferenceNewborn R x s v else [])

theorem seeded_reference_pop_full (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R)
    (hND : roots.Nodup) (gate : RefFIFOState V→Prop) (x : Finset V→Bool)
    (i : ℕ) (v : V) (Q : List V) (hg : gate (seededReferenceState R roots gate x i))
    (hQ : (seededReferenceState R roots gate x i).queue=v::Q) :
    let s := seededReferenceState R roots gate x i
    let B := seededReferenceNewborn R x s v
    seededReferenceState R roots gate x (i+1)=⟨s.found∪B.toFinset,Q++B,none,insert v s.processed⟩ := by
  dsimp only
  let s := seededReferenceState R roots gate x i
  let t := seededReferenceState R roots gate x (i+1)
  have hs := seededReferenceState_clean R roots hRoots hND gate x i
  have hv : v∈s.found := by change v∈(seededReferenceState R roots gate x i).found; rw [hs.all,hQ]; simp
  have hV := hs.found hv
  have hTime : 1+(R.erase v).toList.length+1=R.card+1 := by
    rw [length_toList,card_erase_of_mem hV]
    have hp := card_pos.mpr ⟨v,hV⟩
    omega
  have hS : s=⟨s.found,v::Q,none,s.processed⟩ := by
    have he : s.scan=none := hs.scan
    rw [←hQ,←he]
  have hA : seededReferenceAdvance R gate s=R.card+1 := ite_eq_left ⟨hg,by change s.queue=v::Q at hQ; simp [hQ]⟩
  have hh := reference_row_finish_from_queue R [] (R.card+1) (Nat.lt_succ_self _)
    x s.found s.processed Q v hs.found hv
  dsimp only at hh
  rw [hTime,←hS] at hh
  rw [seededReferenceState_next,hA]
  unfold seededReferenceFIFO
  rw [reference_birth_run_eq,hh]
  rfl

theorem seeded_reference_discovery_invariant (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R)
    (hND : roots.Nodup) (gate : RefFIFOState V→Prop) (x : Finset V→Bool) (i : ℕ) :
    let s := seededReferenceState R roots gate x i
    let L := seededReferenceDiscovery R roots gate x i
    L.Nodup ∧ L.toFinset=s.found ∧ L.drop s.processed.card=s.queue ∧ roots <+: L := by
  dsimp only
  induction i with
  | zero =>
    simp [seededReferenceState,seededReferenceTime,seededReferenceStart,seededReferenceDiscovery,
      AnchoredExposure.run,hND]
  | succ i ih =>
    let s := seededReferenceState R roots gate x i
    let t := seededReferenceState R roots gate x (i+1)
    let L := seededReferenceDiscovery R roots gate x i
    let L' := seededReferenceDiscovery R roots gate x (i+1)
    change L.Nodup ∧ L.toFinset=s.found ∧ L.drop s.processed.card=s.queue ∧ roots <+: L at ih
    obtain ⟨hN,hF,hQ,hP⟩ := ih
    have hs := seededReferenceState_clean R roots hRoots hND gate x i
    change L'.Nodup ∧ L'.toFinset=t.found ∧ L'.drop t.processed.card=t.queue ∧ roots <+: L'
    by_cases hRun : gate s ∧ s.queue≠[]
    · obtain ⟨v,Q,hQ'⟩ := List.exists_cons_of_ne_nil hRun.2
      let B := seededReferenceNewborn R x s v
      have hv : v∈s.found := by change v∈(seededReferenceState R roots gate x i).found; rw [hs.all,hQ']; simp
      have hNew : B.toFinset=(R\s.found).filter (fun u=>x {v,u}=true) :=
        reference_row_ordinary_candidate R s.found x v hv
      have hBL : List.Disjoint L B := by
        intro j hjL hjB
        have hJ : j∈s.found := hF ▸ List.mem_toFinset.mpr hjL
        have hj : j∈B.toFinset := List.mem_toFinset.mpr hjB
        rw [hNew] at hj
        exact (mem_sdiff.mp (mem_filter.mp hj).1).2 hJ
      have hBN : B.Nodup := (refFIFO_batch_finish_clean R x s hs v Q hQ').2.2.2.2
      have ht : t=⟨s.found∪B.toFinset,Q++B,none,insert v s.processed⟩ :=
        seeded_reference_pop_full R roots hRoots hND gate x i v Q hRun.1 hQ'
      have hL' : L'=L++B := by
        unfold L' seededReferenceDiscovery
        change L++(if gate s then match s.queue with | []=>[] | v::_=>seededReferenceNewborn R x s v else [])=_
        simp [hRun.1,hQ',B]
      have hNo : v∉s.processed := fun he=>disjoint_left.mp hs.disjoint he (by simp [s,hQ'])
      have hCard : t.processed.card=s.processed.card+1 := by rw [ht]; exact card_insert_of_notMem hNo
      rw [hL']
      refine ⟨List.nodup_append.mpr ⟨hN,hBN,fun _ ha _ hb h => hBL ha (h.symm ▸ hb)⟩,?_ ,?_,hP.trans (List.prefix_append _ _)⟩
      · rw [List.toFinset_append,hF,ht]
      · have hLe := (forest_planted_label_at_queue_head L v v s.processed.card Q (hQ.trans hQ')).1
        rw [hCard,List.drop_append_of_le_length (by omega),←List.drop_drop,hQ,hQ']
        simp [ht]
    · have ht : t=s := by
        unfold t
        rw [seededReferenceState_next]
        exact congrArg (fun j=>(seededReferenceFIFO R).run x j s)
          (ite_eq_right hRun : seededReferenceAdvance R gate s=0)
      have hL' : L'=L := by
        unfold L' seededReferenceDiscovery
        change L++(if gate s then match s.queue with | []=>[] | v::_=>seededReferenceNewborn R x s v else [])=_
        by_cases hg : gate s
        · have he : s.queue=[] := not_not.mp (fun hn=>hRun ⟨hg,hn⟩)
          simp [hg,he]
        · simp [hg]
      rw [ht,hL']
      exact ⟨hN,hF,hQ,hP⟩

#print axioms seeded_reference_discovery_invariant
end
end JSP960.CriticalQuery.FixedSample
