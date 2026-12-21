module

public import CriticalQueryReferenceBirthSlotGeometry
public import CriticalQueryReferenceActionClock
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem reference_single_scan_reads_only_head
    (R : Finset V) (roots : List V) (cap : ℕ) (x : Finset V→Bool)
    (D Z : Finset V) (Q L : List V) (v : V)
    (he : v∉e) (b : Bool) :
    (e,b)∉(referenceFIFO R roots cap).readTrace x (L.length+1) ⟨D,Q,some (v,L),Z⟩ := by
  let F := referenceFIFO R roots cap
  induction L generalizing D Q with
  | nil => simp [F,referenceFIFO,refFIFOQuery,AnchoredExposure.readTrace]
  | cons u L ih =>
    by_cases hC : cap≤D.card
    · have hNone : F.query ⟨D,Q,some (v,u::L),Z⟩=none := by simp [F,referenceFIFO,refFIFOQuery,hC]
      have hSame : F.next x ⟨D,Q,some (v,u::L),Z⟩=⟨D,Q,some (v,u::L),Z⟩ := by
        simp [AnchoredExposure.next,hNone,F,referenceFIFO,refFIFOUpdate,hC]
      have hall (n : ℕ) : F.readTrace x n ⟨D,Q,some (v,u::L),Z⟩=[] := by
        induction n with
        | zero => rfl
        | succ n hn => simpa only [AnchoredExposure.readTrace,hNone,Option.elim,hSame] using hn
      rw [hall]
      simp
    · by_cases hv : v∈D
      · have hQ : F.query ⟨D,Q,some (v,u::L),Z⟩=some {v,u} := by
          simp [F,referenceFIFO,refFIFOQuery,hC,hv]
        have hl : (u::L).length+1=(L.length+1)+1 := by simp
        rw [hl]
        change (e,b)∉F.readTrace x _ _
        simp only [AnchoredExposure.readTrace,hQ,Option.elim,List.mem_cons,not_or]
        refine ⟨fun hx=>he (by have hz : e={v,u} := congrArg Prod.fst hx; rw [hz]; simp),?_⟩
        by_cases hU : x {v,u}=true∧u∉D
        · have hn : F.next x ⟨D,Q,some (v,u::L),Z⟩=⟨insert u D,Q++[u],some (v,L),Z⟩ := by
            simp [AnchoredExposure.next,hQ,F,referenceFIFO,refFIFOUpdate,refFIFOQuery,hC,hv,hU]
          rw [hn]
          exact ih _ _
        · have hn : F.next x ⟨D,Q,some (v,u::L),Z⟩=⟨D,Q,some (v,L),Z⟩ := by
            simp [AnchoredExposure.next,hQ,F,referenceFIFO,refFIFOUpdate,refFIFOQuery,hC,hv,hU]
          rw [hn]
          exact ih _ _
      · have hNone : F.query ⟨D,Q,some (v,u::L),Z⟩=none := by
          simp [F,referenceFIFO,refFIFOQuery,hC,hv]
        have hn : F.next x ⟨D,Q,some (v,u::L),Z⟩=⟨D,Q,some (v,L),Z⟩ := by
          simp [AnchoredExposure.next,hNone,F,referenceFIFO,refFIFOUpdate,hC,hv]
        change (e,b)∉F.readTrace x ((L.length+1)+1) _
        simp only [AnchoredExposure.readTrace,hNone,Option.elim,hn]
        exact ih _ _

theorem reference_macro_pop_never_reads_away_from_parent
    (R : Finset V) (x : Finset V→Bool) (s : RefFIFOState V) (hc : RefFIFOBatchClean R s)
    (v : V) (Q : List V) (hQ : s.queue=v::Q) (e : Finset V) (he : v∉e) (b : Bool) :
    (e,b)∉(referenceFullFIFO R).readTrace x (R.card+1) s := by
  let F := referenceFullFIFO R
  have hv : v∈s.found := by rw [hc.all,hQ]; simp
  have hR := hc.found hv
  have hB : (R.erase v).toList.length+2=R.card+1 := by
    rw [length_toList,card_erase_of_mem hR]
    have := card_pos.mpr ⟨v,hR⟩
    omega
  have hCap : ¬R.card+1≤s.found.card := by
    have := card_le_card hc.found
    omega
  have hNone : F.query s=none := by
    simp [F,referenceFullFIFO,referenceFIFO,refFIFOQuery,hc.scan]
  have hNext : F.next x s=⟨s.found,Q,some (v,(R.erase v).toList),s.processed⟩ := by
    simp [AnchoredExposure.next,hNone,F,referenceFullFIFO,referenceFIFO,refFIFOUpdate,hc.scan,hQ,hCap]
  rw [←hB]
  change (e,b)∉F.readTrace x ((R.erase v).toList.length+1+1) s
  simp only [AnchoredExposure.readTrace,hNone,Option.elim,hNext]
  exact reference_single_scan_reads_only_head R R.toList (R.card+1) x s.found s.processed Q
    (R.erase v).toList v he b

/-- If neither endpoint has been processed before the birth row,
the row has a third vertex as parent, and by row end both endpoints
are found, this pair is unread by the entire birth-only transcript. -/
theorem reference_birth_pair_unread_by_whole_row
    (R : Finset V) (x : Finset V→Bool) (i n : ℕ)
    (hr : (referenceActionState R (fun _=>True) x i).processed.card<R.card)
    (v : V) (Q : List V) (hQ : (referenceActionState R (fun _=>True) x i).queue=v::Q)
    (e : Finset V) (he : v∉e) (b : Bool)
    (hBefore : Disjoint e (referenceActionState R (fun _=>True) x i).processed)
    (hAfter : e⊆(referenceActionState R (fun _=>True) x (i+1)).found)
    (hn : referenceActionTime R (fun _=>True) x (i+1)≤n) :
    (e,b)∉(referenceBirthOnlyFIFO R R.toList (R.card+1)).readTrace x n refFIFOStart := by
  let F := referenceFullFIFO R
  let A := referenceBirthOnlyFIFO R R.toList (R.card+1)
  let g : RefFIFOState V→Prop := fun _=>True
  let s := referenceActionState R g x i
  let k := referenceActionTime R g x i
  have hc := referenceActionState_clean R g x i
  change s.processed.card<R.card at hr
  change s.queue=v::Q at hQ
  have hm : referenceActionTime R g x (i+1)=k+(R.card+1) := by
    change k+referenceActionAdvance R g s=_
    simp [referenceActionAdvance,g,hr,hQ]
  have hh : k+(R.card+1)≤n := by rwa [←hm]
  have hdecomp : n=k+((R.card+1)+(n-(k+(R.card+1)))) := by omega
  rw [hdecomp,reference_trace_append_runs,reference_trace_append_runs]
  have hS : A.run x k refFIFOStart=s := reference_birth_run_eq R R.toList (R.card+1) k x refFIFOStart
  rw [hS]
  simp only [List.mem_append,not_or]
  refine ⟨?_,?_,?_⟩
  · intro hm
    have hread := reference_birth_trace_in_ref R R.toList (R.card+1) k x refFIFOStart e b hm
    obtain ⟨z,hze,hzr⟩ := referenceFIFO_every_read_has_reached_endpoint R R.toList (R.card+1) k x
      refFIFOStart e b hread
    change RefFIFORowReached s z at hzr
    rcases hzr with hz|⟨l,hl⟩
    · exact disjoint_left.mp hBefore hze hz
    · have hNone : s.scan=none := hc.scan
      rw [hNone] at hl
      contradiction
  · intro hm
    exact reference_macro_pop_never_reads_away_from_parent R x s hc v Q hQ e he b
      (reference_birth_trace_in_ref R R.toList (R.card+1) (R.card+1) x s e b hm)
  · have heA : A.run x (R.card+1) s=referenceActionState R g x (i+1) := by
      rw [show A.run x (R.card+1) s=F.run x (R.card+1) s from
        reference_birth_run_eq R R.toList (R.card+1) (R.card+1) x s]
      rw [referenceActionState_next]
      change _=F.run x (referenceActionAdvance R g s) s
      simp [referenceActionAdvance,g,hr,hQ]
    exact reference_birth_never_reads_found R R.toList (R.card+1) _ x _ e b (by rwa [heA])

#print axioms reference_birth_pair_unread_by_whole_row
end
end JSP960.CriticalQuery.FixedSample

