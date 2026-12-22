module

public import CriticalQueryActualLateReferenceGraphMarked
public import CriticalQueryReferenceFIFOLateDensity
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem ordinary_macro_visits_every_completed_row (R : Finset V) (x : Finset V→Bool)
    (i : ℕ) (hi : i≤R.card) : ∃ j≤2*i,
      referenceActionState R (fun _=>True) x j=referenceBatchState R x i := by
  let g : RefFIFOState V→Prop := fun _=>True
  let S := referenceActionState R g x
  let B := referenceBatchState R x
  induction i with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ i ih =>
    obtain ⟨j,hj,hEq⟩:=ih (i.le_succ.trans hi)
    change S j=B i at hEq
    have hP : (S j).processed.card=i := by
      rw [hEq]
      exact (referenceBatchState_clean_card R x i (i.le_succ.trans hi)).2
    have hlt : (S j).processed.card<R.card := by rw [hP]; exact Nat.lt_of_succ_le hi
    have hGood : g (S j) ∧ (S j).processed.card<R.card := ⟨True.intro,hlt⟩
    have hReady := referenceReadyState_clean R x i (Nat.lt_of_succ_le hi)
    obtain ⟨_,hReadyP,_,v,Q,hReadyQ⟩:=hReady
    by_cases he : (S j).queue=[]
    · have hTime : referenceActionAdvance R g (S j)=referencePreRowTime (B i) := by
        have hEq' : (B i).queue=[] := hEq ▸ he
        simp [referenceActionAdvance,referencePreRowTime,hGood,he,hEq']
      have hd : S (j+1)=referenceReadyState R x i := by
        change referenceActionState R g x (j+1)=_
        rw [referenceActionState_next,referenceReadyState_eq]
        change (referenceFullFIFO R).run x (referenceActionAdvance R g (S j)) (S j)=_
        rw [hTime,hEq]
      have hh : referenceActionAdvance R g (S (j+1))=R.card+1 := by
        rw [hd]
        have hStop : g (referenceReadyState R x i) ∧ (referenceReadyState R x i).processed.card<R.card :=
          ⟨True.intro,by rw [hReadyP]; exact Nat.lt_of_succ_le hi⟩
        simp [referenceActionAdvance,hStop,hReadyQ]
      refine ⟨j+2,by omega,?_⟩
      change referenceActionState R g x (j+1+1)=_
      rw [referenceActionState_next,referenceBatchState_succ]
      change (referenceFullFIFO R).run x (referenceActionAdvance R g (S (j+1))) (S (j+1))=_
      rw [hh,hd]
    · have hT : referencePreRowTime (B i)=0 := by
        have hn : (B i).queue≠[] := fun hy=>he (hEq.symm ▸ hy)
        simp [referencePreRowTime,hn]
      have hReady : referenceReadyState R x i=S j := by
        rw [referenceReadyState_eq]
        change (referenceFullFIFO R).run x (referencePreRowTime (B i)) (B i)=_
        rw [hT,hEq]
        rfl
      refine ⟨j+1,by omega,?_⟩
      change referenceActionState R g x (j+1)=_
      rw [referenceActionState_next,referenceBatchState_succ,hReady]
      change (referenceFullFIFO R).run x (referenceActionAdvance R g (S j)) (S j)=_
      simp [referenceActionAdvance,hGood,he]

def criticalCalendarLateMiss {W : ℕ} (K T : ℕ) (a : Path (IntegerAction W) T) : Prop :=
  ∀ j≤T,
    let h := finalHistory j [] (chronologicalFixedCounts (finiteCountCalendar T a) j)
    K≤ordinalPopCount h → (ordinalFromCounts h).queue≠[]

theorem critical_reference_calendar_miss_subset
    (R : Finset V) (W K T : ℕ) (hW : R.card≤W+2) (hT : T≤R.card) (hTK : 4*K≤T)
    (x : Finset V→Bool)
    (hm : criticalCalendarLateMiss K T (refMacroCountPath R W T x)) :
    referenceLateMiss R K x := by
  intro i hi h2 hQ
  have hR : i≤R.card := by omega
  obtain ⟨j,hj,he⟩:=ordinary_macro_visits_every_completed_row R x i hR
  have hjT : j≤T := by omega
  let O := physicalReferenceCountStep R W
  let a := refMacroCountPath R W T x
  let c := finiteCountCalendar T a
  have hEq (k : ℕ) (hk : k<T) : c k=O k x := by
    unfold c a finiteCountCalendar refMacroCountPath
    rw [dite_eq_left hk,reference_graph_path_pointwise,zero_add]
  have hHist (k : ℕ) (hk : k≤T) : finalHistory k [] (chronologicalFixedCounts c k)=referenceGraphHistory O k x := by
    rw [chronological_script_as_reference_history]
    induction k with
    | zero => rfl
    | succ j ih =>
      change c j::referenceGraphHistory (fun k (_ : Unit)=>c k) j ()=
        O j x::referenceGraphHistory O j x
      rw [hEq j hk,ih (j.le_succ.trans hk)]
  have hH := hHist j hjT
  have hp : ordinalPopCount (referenceGraphHistory O j x)=i := by
    rw [ref_macro_pop_count R W x j (hjT.trans hT),he]
    exact (referenceBatchState_clean_card R x i hR).2
  have hL := (ordinary_reference_count_state_aligned R x W j hW (hjT.trans hT)).1
  change (referenceActionState R (fun _=>True) x j).queue.length=(ordinalFromCounts (referenceGraphHistory O j x)).queue.length at hL
  rw [he] at hL
  have hN := hm j hjT
  change K≤ordinalPopCount (finalHistory j [] (chronologicalFixedCounts c j))→
    (ordinalFromCounts (finalHistory j [] (chronologicalFixedCounts c j))).queue≠[] at hN
  rw [hH,hp] at hN
  exact hN hi (List.length_eq_zero_iff.mp (hL.symm.trans hQ))

#print axioms critical_reference_calendar_miss_subset
end
end JSP960.CriticalQuery.FixedSample

