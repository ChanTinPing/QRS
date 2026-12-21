module

public import CriticalQuerySeededReferenceCount
public import CriticalQueryActualLateReferenceCountPath
public import CriticalQueryTrueResidualForestNativeCorePlantedVisible
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def seededReferenceKnown (s W : ℕ) : List (IntegerAction W)→ℕ
  | [] => s
  | none::h => seededReferenceKnown s W h
  | some x::h => seededReferenceKnown s W h+x.val

def seededReferenceCapGate (T : ℕ) (s : RefFIFOState V) : Prop := s.found.card≤T

theorem seededReference_count_pop (R : Finset V) (roots : List V)
    (hRoots : roots.toFinset⊆R) (hND : roots.Nodup) (gate : RefFIFOState V→Prop)
    (x : Finset V→Bool) (i : ℕ) (v : V) (Q : List V)
    (hGate : gate (seededReferenceState R roots gate x i))
    (hQ : (seededReferenceState R roots gate x i).queue=v::Q) :
    let s := seededReferenceState R roots gate x i
    let t := seededReferenceState R roots gate x (i+1)
    let B := (R\s.found).filter (fun u=>x {v,u}=true)
    t.found.card=s.found.card+B.card ∧ t.queue.length=Q.length+B.card := by
  dsimp only
  let s := seededReferenceState R roots gate x i
  let t := seededReferenceState R roots gate x (i+1)
  let B := (R\s.found).filter (fun u=>x {v,u}=true)
  have h := seededReferenceState_clean R roots hRoots hND gate x i
  have hv : v∈s.found := by change v∈(seededReferenceState R roots gate x i).found; rw [h.all,hQ]; simp
  have hVr : v∈R := h.found hv
  have hA : seededReferenceAdvance R gate s=R.card+1 := by
    unfold seededReferenceAdvance
    exact if_pos ⟨hGate,by simp [s,hQ]⟩
  have hEq : t=(referenceFIFO R R.toList (R.card+1)).run x (R.card+1) s := by
    unfold t
    rw [seededReferenceState_next,hA,seededReference_whole_row R x s h v Q hQ]
    rfl
  have hS : s=⟨s.found,v::Q,none,s.processed⟩ := by
    have hs := h.scan
    rw [←hQ,←hs]
  -- Recover the actual newborn list and its disjointness before counting.
  have hTime : 1+(R.erase v).toList.length+1=R.card+1 := by
    rw [length_toList,card_erase_of_mem hVr]
    have hp := card_pos.mpr ⟨v,hVr⟩
    omega
  let b := referenceRowBirthList x v s.found (R.erase v).toList
  have hb : b.toFinset=B := reference_row_ordinary_candidate R s.found x v hv
  have hRows := reference_row_finish_from_queue R R.toList (R.card+1) (Nat.lt_succ_self _)
    x s.found s.processed Q v h.found hv
  dsimp only at hRows
  rw [hTime,←hS,←hEq] at hRows
  change t=⟨s.found∪b.toFinset,Q++b,none,insert v s.processed⟩ at hRows
  have hNd := (refFIFO_batch_finish_clean R x s h v Q hQ).2.2.2.2
  have hDis : Disjoint s.found B := disjoint_left.mpr (fun u hu huB=>
    (mem_sdiff.mp (mem_filter.mp huB).1).2 hu)
  constructor
  · rw [congrArg RefFIFOState.found hRows]
    change (s.found∪b.toFinset).card=_
    rw [hb,card_union_of_disjoint hDis]
  · rw [congrArg RefFIFOState.queue hRows]
    change (Q++b).length=_
    rw [List.length_append,←List.toFinset_card_of_nodup hNd,hb]

theorem seededReference_count_calendar (R : Finset V) (roots : List V)
    (hRoots : roots.toFinset⊆R) (hND : roots.Nodup) (T W : ℕ) (hW : R.card≤W+2)
    (x : Finset V→Bool) (i : ℕ) :
    let h := referenceGraphHistory (seededReferenceCountStep R roots (seededReferenceCapGate T) W) i x
    let s := seededReferenceState R roots (seededReferenceCapGate T) x i
    seededReferenceKnown roots.length W h=s.found.card ∧
     (s.found.card≤T→forestPlantedVisibleWidth roots.length W h=s.queue.length) := by
  dsimp only
  induction i with
  | zero =>
    simp [seededReferenceState,seededReferenceTime,seededReferenceStart,referenceGraphHistory,
      seededReferenceKnown,forestPlantedVisibleWidth,List.toFinset_card_of_nodup hND,AnchoredExposure.run]
  | succ i ih =>
    let gate := seededReferenceCapGate (V:=V) T
    let s := seededReferenceState R roots gate x i
    let t := seededReferenceState R roots gate x (i+1)
    let h := referenceGraphHistory (seededReferenceCountStep R roots gate W) i x
    let z := seededReferenceCountStep R roots gate W i x
    change seededReferenceKnown roots.length W h=s.found.card ∧
      (s.found.card≤T→forestPlantedVisibleWidth roots.length W h=s.queue.length) at ih
    change seededReferenceKnown roots.length W (z::h)=t.found.card ∧
      (t.found.card≤T→forestPlantedVisibleWidth roots.length W (z::h)=t.queue.length)
    by_cases hRun : gate s ∧ s.queue≠[]
    · obtain ⟨v,Q,hQ⟩ := List.exists_cons_of_ne_nil hRun.2
      let B := (R\s.found).filter (fun u=>x {v,u}=true)
      have hB : B.card≤W+2 := (card_le_card ((filter_subset _ _).trans sdiff_subset)).trans hW
      have hz : z=some ⟨B.card,hB.trans_lt (Nat.lt_succ_self _)⟩ := by
        simp only [z,seededReferenceCountStep]
        change (if gate s then physicalReferenceIntegerCount R W s x else none)=_
        rw [if_pos hRun.1]
        simp only [physicalReferenceIntegerCount,hQ,List.head?_cons,Option.map_some]
        apply congrArg some
        apply Fin.ext
        exact min_eq_right hB
      have ht := seededReference_count_pop R roots hRoots hND gate x i v Q hRun.1 hQ
      change t.found.card=s.found.card+B.card ∧ t.queue.length=Q.length+B.card at ht
      have hF : s.found.card≤T := hRun.1
      rw [hz]
      simp only [seededReferenceKnown,forestPlantedVisibleWidth,ih.1,ih.2 hF,hQ,List.length_cons]
      exact ⟨ht.1.symm,fun _=>by rw [ht.2]; omega⟩
    · have ht : t=s := by
        unfold t
        rw [seededReferenceState_next]
        exact congrArg (fun j=>(seededReferenceFIFO R).run x j s)
          (if_neg hRun : seededReferenceAdvance R gate s=0)
      have hz : z=none := by
        by_cases hg : gate s
        · have hQ : s.queue=[] := by
            by_contra hn
            exact hRun ⟨hg,hn⟩
          simp [z,seededReferenceCountStep,show seededReferenceCapGate T s from hg,s,hQ,physicalReferenceIntegerCount]
        · exact if_neg hg
      rw [hz,ht]
      simp only [seededReferenceKnown,forestPlantedVisibleWidth,ih.1,true_and]
      intro hS
      have hQ : s.queue=[] := by
        by_contra hN
        exact hRun ⟨hS,hN⟩
      simp [hQ]

#print axioms seededReference_count_calendar
end
end JSP960.CriticalQuery.FixedSample
