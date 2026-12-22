module

public import CriticalQueryActualLateNativeReferenceCyclicPin
public import CriticalQueryTrueResidualForestActualRosterERMask
public import CriticalQueryActualLateNativeNestedCondition
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference SimpleGraph
open scoped Classical
noncomputable section

theorem native_eventProb_atom_mass {X : Type*} [Fintype X] (P : FiniteLaw X) (a : X) :
    eventProb P (fun b=>b=a)=P.mass a := by
  classical
  let f := (fun b : X=>if b=a then P.mass b else 0)
  have h := Finset.sum_eq_single (s:=(univ : Finset X)) (f:=f) a
    (fun b _ hb=>ite_eq_right hb) (fun hh=>(hh (mem_univ a)).elim)
  change (∑ i,f i)=P.mass a
  rw [h]
  simp [f]

theorem native_reference_closed_pins_at_key (r : ℕ) (K : Finset ℕ)
    (w : Finset (Fin r)→Bool) :
    let C := nativeLabelledCycleKey r K (nativeReferenceCycleBitsRead r w)
    ∀ a∈C.1,∀ b∈univ\C.1,w {a,b}=false := by
  classical
  intro C a ha b hb
  have hb' := (mem_sdiff.mp hb).2
  have hab : a≠b := fun hh=>hb' (hh ▸ ha)
  cases h : w {a,b}
  · rfl
  · have he := (native_reference_cycle_pairs_mem r w a b).mpr ⟨hab,h⟩
    have hC := native_labelled_cycle_key_closed r K (nativeReferenceCycleBitsRead r w)
      (native_reference_cycle_pairs_well_formed r w)
    exact (hb' (hC.2.1 _ (hC.2.2 _ he (Or.inl ha))).2).elim

set_option maxHeartbeats 3000000 in
theorem native_reference_acyclic_key_via_closed_kernel
    (r : ℕ) (K : Finset ℕ) (q : ℝ) (hq : 0<q) (h1 : q<1)
    (w : Finset (Fin r)→Bool) (hw : erTriangleFree (univ : Finset (Fin r)) w)
    (hA : 0<eventProb (nativeERResidualLabelledLaw r q hq h1) (fun E=>
      let C := nativeLabelledCycleKey r K (nativeReferenceCycleBitsRead r w)
      nativeLabelledCycleKey r K E=C ∧ nativeCycleOutsideAcyclic r C E)) :
    let C := nativeLabelledCycleKey r K (nativeReferenceCycleBitsRead r w)
    let Q := nativeERResidualLabelledLaw r q hq h1
    let A := fun E=>nativeLabelledCycleKey r K E=C ∧ nativeCycleOutsideAcyclic r C E
    ∀ (R : FiniteLaw (Finset (nativeForestPositions r C×nativeForestPositions r C))),
    let Z := native_reference_closed_pins (univ : Finset (Fin r)) C.1 w
    let TF := erTriangleFree (univ : Finset (Fin r))
    let P := bitField (E:=Finset (Fin r)) q hq.le h1.le
    let G := fun x : Finset (Fin r)→Bool=>
      (forestRosterBitGraph (univ\C.1) (fun e=>x e.val)).IsAcyclic
    (∀ F : Finset (nativeForestPositions r C×nativeForestPositions r C)→Prop,
      eventProb P (fun x=>Z (fun e=>x e.val)∧TF x∧G x∧F (nativeMaskedForestRead r C (nativeReferenceCycleBitsRead r x)))/
      eventProb P (fun x=>Z (fun e=>x e.val)∧TF x∧G x)=eventProb R F) →
    mapLaw (nativeConditionalFiniteLaw Q A hA) (nativeMaskedForestRead r C)=R := by
  classical
  intro C Q A R Z TF base G hKernel
  let read := nativeReferenceCycleBitsRead r
  let P := criticalReferenceTFLaw (univ : Finset (Fin r)) q hq h1
  have hQ : Q=mapLaw P read := native_er_uniform_relabel_is_same_TF_law r q hq h1
  have hRatio (B : Finset (Fin r×Fin r)→Prop) :
      eventProb Q B=eventProb base (fun x=>TF x∧B (read x))/eventProb base TF := by
    rw [hQ,native_eventProb_mapLaw_pullback]
    exact native_reference_TF_event_ratio r q hq h1 (B ∘ read)
  have hTf : 0<eventProb base TF := eventProb_of_positive_atom _ _ w hw (er_bit_atom_positive hq h1 _)
  have hE (x : Finset (Fin r)→Bool) : A (read x)↔Z (fun e=>x e.val)∧G x :=
    native_reference_acyclic_key_fibre_bits r K w x
  apply eqLaw_of_mass
  funext a
  let B := fun E : Finset (Fin r×Fin r)=>nativeMaskedForestRead r C E=a
  have hp₁ : (mapLaw (nativeConditionalFiniteLaw Q A hA) (nativeMaskedForestRead r C)).mass a=
      eventProb (nativeConditionalFiniteLaw Q A hA) B := native_finite_key_mass _ _ _
  have hp₂ : R.mass a=eventProb R (fun b=>b=a) := (native_eventProb_atom_mass R a).symm
  rw [hp₁,hp₂,native_conditioned_eventProb_ratio,hRatio,hRatio,div_div_div_cancel_right₀ hTf.ne']
  have hNum : (fun x=>TF x∧A (read x)∧B (read x))=
      (fun x=>Z (fun e=>x e.val)∧TF x∧G x∧B (read x)) := by
    funext x
    exact propext (by rw [hE]; tauto)
  have hDen : (fun x=>TF x∧A (read x))=(fun x=>Z (fun e=>x e.val)∧TF x∧G x) := by
    funext x
    exact propext (by rw [hE]; tauto)
  rw [hNum,hDen]
  exact hKernel (·=a)

#print axioms native_reference_acyclic_key_via_closed_kernel
end
end JSP960.CriticalQuery.FixedSample

