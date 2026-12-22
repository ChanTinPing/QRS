module

public import CriticalQueryActualLateReferenceCountAlignment
public import CriticalQueryReferenceActionPath
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem reference_ordinary_action_tape_truncate (R : Finset V) (x y : Finset V→Bool)
    (i k : ℕ) (hj : i≤k)
    (hT : referenceActionTape R (fun _=>True) k x=referenceActionTape R (fun _=>True) k y) :
    referenceActionTape R (fun _=>True) i x=referenceActionTape R (fun _=>True) i y := by
  let g : RefFIFOState V→Prop := fun _=>True
  apply (referenceActionTape_fiber R g i x y).mpr
  exact reference_fifo_tape_truncate_eq R x y _ _ (referenceActionTime_mono R g x hj)
    ((referenceActionTape_fiber R g k x y).mp hT)

omit [Fintype V] in
theorem reference_ordinary_count_observable_at_next_tape (R : Finset V) (x y : Finset V→Bool)
    (W i : ℕ) (hi : i<R.card)
    (hT : referenceActionTape R (fun _=>True) (i+1) x=referenceActionTape R (fun _=>True) (i+1) y) :
    physicalReferenceCountStep R W i x=physicalReferenceCountStep R W i y := by
  let g : RefFIFOState V→Prop := fun _=>True
  let s := referenceActionState R g x i
  have hs : s=referenceActionState R g y i:=referenceActionState_known R g i x y
    (reference_ordinary_action_tape_truncate R x y i (i+1) i.le_succ hT)
  have ht := referenceActionState_known R g (i+1) x y hT
  change physicalReferenceIntegerCount R W s x=physicalReferenceIntegerCount R W (referenceActionState R g y i) y
  rw [←hs]
  cases hQ : s.queue with
  | nil => simp [physicalReferenceIntegerCount,hQ]
  | cons v L =>
    have hx := referenceAction_pop_coordinates R g x i
      ⟨True.intro,(ordinary_reference_processed_le_actions R x i).trans_lt hi⟩ v L hQ
    have hy := referenceAction_pop_coordinates R g y i
      ⟨True.intro,(ordinary_reference_processed_le_actions R y i).trans_lt hi⟩ v L (hs ▸ hQ)
    have hX := congrArg Prod.snd hx
    have hY := congrArg Prod.snd hy
    change _=s.found.card+((R\s.found).filter (fun u=>x {v,u}=true)).card at hX
    rw [←hs] at hY
    change _=s.found.card+((R\s.found).filter (fun u=>y {v,u}=true)).card at hY
    rw [ht,hY] at hX
    have hE := Nat.add_left_cancel hX
    simp [physicalReferenceIntegerCount,hQ,hE]

omit [Fintype V] in
theorem reference_ordinary_count_history_observable (R : Finset V) (x y : Finset V→Bool)
    (W i : ℕ) (hi : i≤R.card)
    (hT : referenceActionTape R (fun _=>True) i x=referenceActionTape R (fun _=>True) i y) :
    referenceGraphHistory (physicalReferenceCountStep R W) i x=
      referenceGraphHistory (physicalReferenceCountStep R W) i y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change physicalReferenceCountStep R W i x::referenceGraphHistory (physicalReferenceCountStep R W) i x=
      physicalReferenceCountStep R W i y::referenceGraphHistory (physicalReferenceCountStep R W) i y
    rw [reference_ordinary_count_observable_at_next_tape R x y W i (Nat.lt_of_succ_le hi) hT,
      ih (i.le_succ.trans hi) (reference_ordinary_action_tape_truncate R x y i (i+1) i.le_succ hT)]

theorem reference_ordinary_count_history_factor (R : Finset V) (W i : ℕ) (hW : R.card≤W+2) (hi : i≤R.card)
    (q : ℝ) (hq : 0<q) (hq1 : q<1) (h : List (IntegerAction W)) (E : IntegerAction W→Prop) :
    let p := bitField (E:=Finset V) q hq.le hq1.le
    let O := physicalReferenceCountStep R W
    let L := referenceIntegerKernel q hq.le hq1.le (literalReferenceRemaining R.card)
    eventProb p (fun x=>referenceGraphHistory O i x=h ∧ E (O i x))=
      eventProb p (fun x=>referenceGraphHistory O i x=h)*eventProb (L h) E := by
  classical
  let p := bitField (E:=Finset V) q hq.le hq1.le
  let O := physicalReferenceCountStep R W
  let T := referenceActionTape R (fun _=>True) i
  let L := referenceIntegerKernel (W:=W) q hq.le hq1.le (literalReferenceRemaining R.card)
  let vis (z : ℕ×List (Finset V×Bool)) : List (IntegerAction W) :=
    if hz : ∃ x,T x=z then referenceGraphHistory O i (Classical.choose hz) else []
  have hv (x : Finset V→Bool) : vis (T x)=referenceGraphHistory O i x := by
    have hz : ∃ y,T y=T x := ⟨x,rfl⟩
    rw [show vis (T x)=referenceGraphHistory O i (Classical.choose hz) by simp only [vis,dite_eq_left hz]]
    exact reference_ordinary_count_history_observable R _ x W i hi (Classical.choose_spec hz)
  have hf (z : ℕ×List (Finset V×Bool)) (D : IntegerAction W→Prop) :
      eventProb p (fun x=>T x=z ∧ D (O i x))=eventProb p (fun x=>T x=z)*eventProb (L (vis z)) D := by
    by_cases hz : ∃ x,T x=z
    · obtain ⟨x,rfl⟩ := hz
      have hk : physicalReferenceCountKernel R W q hq.le hq1.le
          (referenceActionState R (fun _=>True) x i)=L (referenceGraphHistory O i x) :=
        ordinary_reference_count_kernel_from_calendar R x W i hW hi q hq.le hq1.le
      rw [hv,←hk]
      exact physical_reference_count_given_tape R W i q hq hq1 x D
    · have hL : (fun x=>T x=z ∧ D (O i x))=(fun _=>False) := by
        funext x
        simp [show T x≠z from fun he=>hz ⟨x,he⟩]
      have hR : (fun x=>T x=z)=(fun _=>False) := by
        funext x
        simp [show T x≠z from fun he=>hz ⟨x,he⟩]
      rw [hL,hR]
      simp [eventProb]
  have HH := reference_visible_coarsen_exact p T vis (O i) L hf h E
  simpa only [hv] using HH

theorem bounded_physical_graph_path_assembly {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
    (p : FiniteLaw Ω) (out : ℕ→Ω→A) (K : List A→FiniteLaw A) (n : ℕ)
    (hOne : ∀ k<n,∀ h a,eventProb p (fun x=>referenceGraphHistory out k x=h ∧ out k x=a)=
      eventProb p (fun x=>referenceGraphHistory out k x=h)*(K h).mass a) :
    mapLaw p (referenceGraphReportPath out n 0)=pathLaw K [] n := by
  classical
  -- The induction is limited to cylinder steps strictly inside the horizon.
  have cly (m k : ℕ) (hm : k+m≤n) (h : List A) (w : Path A m) :
      eventProb p (fun x=>referenceGraphHistory out k x=h ∧ referenceGraphReportPath out m k x=w)=
        eventProb p (fun x=>referenceGraphHistory out k x=h)*(pathLaw K h m).mass w := by
    induction m generalizing k h with
    | zero =>
      cases w
      simp [referenceGraphReportPath,pathLaw,nilLaw]
      apply congrArg (eventProb p)
      funext x
      exact propext ⟨And.left, fun h => ⟨h,rfl⟩⟩
    | succ m ih =>
      have hL : (fun x=>referenceGraphHistory out k x=h ∧ referenceGraphReportPath out (m+1) k x=w)=
          (fun x=>referenceGraphHistory out (k+1) x=w.1::h ∧ referenceGraphReportPath out m (k+1) x=w.2) := by
        funext x
        apply propext
        change (_ ∧ (out k x,referenceGraphReportPath out m (k+1) x)=w) ↔
          (out k x::referenceGraphHistory out k x=w.1::h ∧ _)
        erw [List.cons.injEq,Prod.ext_iff]
        dsimp only
        tauto
      have hH : (fun x=>referenceGraphHistory out (k+1) x=w.1::h)=
          (fun x=>referenceGraphHistory out k x=h ∧ out k x=w.1) := by
        funext x
        simp only [referenceGraphHistory,List.cons.injEq,and_comm]
      rw [hL,ih (k+1) (by omega),hH,hOne k (by omega)]
      change _=eventProb p (fun x=>referenceGraphHistory out k x=h)*
        ((K h).mass w.1*(pathLaw K (w.1::h) m).mass w.2)
      ring
  apply eqLaw_of_mass
  funext w
  have H := cly n 0 (by omega) [] w
  have hH : (fun x : Ω=>referenceGraphHistory out 0 x=[])=fun _=>True := by
    funext x
    simp [referenceGraphHistory]
  rw [←reference_event_atom (mapLaw p (referenceGraphReportPath out n 0)) w,reference_event_mapLaw]
  have hE : (fun x=>referenceGraphHistory out 0 x=[] ∧ referenceGraphReportPath out n 0 x=w)=
      (fun x=>referenceGraphReportPath out n 0 x=w) := by
    funext x
    simp [referenceGraphHistory]
  rw [hE,hH,eventProb_true,one_mul] at H
  exact H

theorem reference_true_graph_uncapped_count_path
    (R : Finset V) (W n : ℕ) (hW : R.card≤W+2) (hn : n≤R.card)
    (q : ℝ) (hq : 0<q) (hq1 : q<1) :
    mapLaw (bitField (E:=Finset V) q hq.le hq1.le)
      (referenceGraphReportPath (physicalReferenceCountStep R W) n 0)=
      pathLaw (referenceIntegerKernel q hq.le hq1.le (literalReferenceRemaining R.card)) [] n := by
  apply bounded_physical_graph_path_assembly
  intro i hi h a
  have H := reference_ordinary_count_history_factor R W i hW (hi.le.trans hn) q hq hq1 h (·=a)
  dsimp only at H
  rw [reference_event_atom] at H
  exact H

#print axioms reference_true_graph_uncapped_count_path
end
end JSP960.CriticalQuery.FixedSample

