module

public import CriticalQueryActualLateReferenceStopGeometry
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem reference_macro_state_prefix_of_fine_tape (R : Finset V) (j i : ℕ) (hi : i≤j)
    (x y : Finset V→Bool)
    (h : referenceActionTape R (fun _=>True) j x=referenceActionTape R (fun _=>True) j y) :
    referenceActionState R (fun _=>True) x i=referenceActionState R (fun _=>True) y i := by
  let g : RefFIFOState V→Prop := fun _=>True
  let t := referenceActionTime R g x j
  have ht := (referenceActionTape_fiber R g j x y).mp h
  have hLe : referenceActionTime R g x i≤t := referenceActionTime_mono R g x hi
  have hTime := referenceActionTime_trace_eq R g x y t i ht hLe
  change (referenceFullFIFO R).run x (referenceActionTime R g x i) refFIFOStart=
     (referenceFullFIFO R).run y (referenceActionTime R g y i) refFIFOStart
  rw [←hTime]
  exact (referenceFullFIFO R).trace_agreement_prefix x y t refFIFOStart ht _ hLe

omit [Fintype V] in
theorem ref_macro_count_of_consecutive_states (R : Finset V) (W i : ℕ) (hi : i<R.card)
    (x : Finset V→Bool) :
    let s := referenceActionState R (fun _=>True) x i
    let t := referenceActionState R (fun _=>True) x (i+1)
    physicalReferenceCountStep R W i x=s.queue.head?.map (fun _=>
      ⟨min (W+2) (t.found\s.found).card,(min_le_left _ _).trans_lt (Nat.lt_succ_self _)⟩) := by
  let s := referenceActionState R (fun _=>True) x i
  let t := referenceActionState R (fun _=>True) x (i+1)
  change physicalReferenceIntegerCount R W s x=s.queue.head?.map (fun _=>
    ⟨min (W+2) (t.found\s.found).card,(min_le_left _ _).trans_lt (Nat.lt_succ_self _)⟩)
  cases hQ : s.queue with
  | nil => simp [physicalReferenceIntegerCount,hQ]
  | cons v L =>
    have h := (referenceAction_pop_exact_birth_set R (fun _=>True) x i
      ⟨True.intro,(ordinary_reference_processed_le_actions R x i).trans_lt hi⟩ v L hQ).1
    change t.found\s.found=(R\s.found).filter (fun u=>x {v,u}=true) at h
    simp [physicalReferenceIntegerCount,hQ,h]

omit [Fintype V] in
theorem ref_macro_count_stopped_fibre_invariance (R : Finset V) (W j : ℕ) (hj : j≤R.card)
    (x y : Finset V→Bool)
    (ht : referenceActionTape R (fun _=>True) j x=referenceActionTape R (fun _=>True) j y) :
    refMacroCountPath R W j x=refMacroCountPath R W j y := by
  apply frozen_path_eq_of_pointwise
  intro i
  rw [refMacroCountPath,refMacroCountPath,reference_graph_path_pointwise,reference_graph_path_pointwise,zero_add]
  have hi : i.val<R.card := i.isLt.trans_le hj
  have hS := reference_macro_state_prefix_of_fine_tape R j i.val i.isLt.le x y ht
  have hT := reference_macro_state_prefix_of_fine_tape R j (i.val+1) (Nat.succ_le_of_lt i.isLt) x y ht
  rw [ref_macro_count_of_consecutive_states R W i.val hi x,ref_macro_count_of_consecutive_states R W i.val hi y]
  simp only [hS,hT]

/-- The conditioning event is the *actual stopped* full reference FIFO
tape, not a fixed artificial scan past the stopping time. The exact
remainder is ER triangle-free on its untouched coordinates. -/
theorem reference_first_late_empty_conditional_residual
    (R : Finset V) (W K T j : ℕ) (hW : R.card≤W+2)
    (hj : j≤T) (hT : T≤R.card) (x : Finset V→Bool) (hTF : erTriangleFree R x)
    (hStop : firstLateEmpty K T (refMacroCountPath R W T x)=some j)
    (q : ℝ) (hq : 0<q) (hq1 : q<1) :
    let f := referenceActionState R (fun _=>True) x j
    let U := R\f.found
    let P := (univ : Finset (Finset V))\U.powersetCard 2
    let A (y : {e // e∉P}→Bool) := erTriangleFree U (inflateRemainder P y)
    let p := bitField (E:=Finset V) q hq.le hq1.le
    let p₁ := bitField (E:={e // e∉P}) q hq.le hq1.le
    let Z (y : Finset V→Bool) := referenceActionTape R (fun _=>True) j y=referenceActionTape R (fun _=>True) j x ∧
      firstLateEmpty K T (refMacroCountPath R W T y)=some j
    0<eventProb p₁ A →
    ∀ B : ({e // e∉P}→Bool)→Prop,
      eventProb p (fun y=>Z y∧(erTriangleFree R y∧B (fun e=>y e.val))) /
      eventProb p (fun y=>Z y∧erTriangleFree R y) =
      eventProb p₁ (fun y=>A y∧B y)/eventProb p₁ A := by
  classical
  let g : RefFIFOState V→Prop := fun _=>True
  let F := referenceFullFIFO R
  let t := referenceActionTime R g x j
  let f := referenceActionState R g x j
  let U := R\f.found
  let P := (univ : Finset (Finset V))\U.powersetCard 2
  let A := fun y : {e // e∉P}→Bool=>erTriangleFree U (inflateRemainder P y)
  let p := bitField (E:=Finset V) q hq.le hq1.le
  let p₁ := bitField (E:={e // e∉P}) q hq.le hq1.le
  let Z := fun y=>referenceActionTape R g j y=referenceActionTape R g j x ∧
      firstLateEmpty K T (refMacroCountPath R W T y)=some j
  let S := fun y=>F.readTrace y t refFIFOStart=F.readTrace x t refFIFOStart
  have hZ : Z=S := by
    funext y
    apply propext
    have hFib : referenceActionTape R g j y=referenceActionTape R g j x↔S y :=
      ⟨fun h=>((referenceActionTape_fiber R g j x y).mp h.symm).symm,
       fun h=>((referenceActionTape_fiber R g j x y).mpr h.symm).symm⟩
    constructor
    · exact fun a=>hFib.mp a.1
    · intro hs
      have ha := hFib.mpr hs
      refine ⟨ha,?_⟩
      have hSame := ref_macro_count_stopped_fibre_invariance R W j (hj.trans hT) y x ha
      have prefix_iff (z : Finset V→Bool) :
          firstLateEmpty K T (refMacroCountPath R W T z)=some j↔
            firstLateEmpty K j (refMacroCountPath R W j z)=some j := by
        rw [first_late_empty_prefix_property K T j hj,refMacroCountPath,report_path_take_prefix]
        rfl
      exact (prefix_iff y).mpr (hSame.symm ▸ (prefix_iff x).mp hStop)
  have hS : 0<eventProb p S :=
    eventProb_of_positive_atom p S x rfl (er_bit_atom_positive hq hq1 x)
  have hTFin : erTriangleFree (R∩f.found) x := fun a ha=>
    hTF a (mem_powersetCard.mpr ⟨(mem_powersetCard.mp ha).1.trans inter_subset_left,(mem_powersetCard.mp ha).2⟩)
  obtain ⟨hEmpty,hScan,_,_⟩:=reference_visible_stop_geometry R W K T j hW hj hT x hStop
  dsimp only
  intro hA B
  change eventProb p (fun y=>Z y∧(erTriangleFree R y∧B (fun e=>y e.val))) /
    eventProb p (fun y=>Z y∧erTriangleFree R y) =
    eventProb p₁ (fun y=>A y∧B y)/eventProb p₁ A
  rw [hZ]
  exact reference_fifo_full_veto_kernel_at_empty R R.toList (R.card+1) t q hq.le hq1.le x
    hS hEmpty hScan hTFin hA B

#print axioms reference_first_late_empty_conditional_residual
end
end JSP960.CriticalQuery.FixedSample
