module

public import CriticalQueryActualLateNativeReferenceCyclicConditionalKernel
public import CriticalQueryTrueResidualForestActualRosterERMaskedKernel
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference SimpleGraph
open scoped Classical
noncomputable section

set_option maxHeartbeats 3000000 in
theorem native_reference_acyclic_key_conditional
    (r : ℕ) (K : Finset ℕ) (q : ℝ) (hq : 0<q) (h1 : q<1)
    (w : Finset (Fin r)→Bool) (hw : erTriangleFree (univ : Finset (Fin r)) w)
    (hA : 0<eventProb (nativeERResidualLabelledLaw r q hq h1) (fun E=>
      let C := nativeLabelledCycleKey r K (nativeReferenceCycleBitsRead r w)
      nativeLabelledCycleKey r K E=C ∧ nativeCycleOutsideAcyclic r C E)) :
    let C := nativeLabelledCycleKey r K (nativeReferenceCycleBitsRead r w)
    let Q := nativeERResidualLabelledLaw r q hq h1
    let A := fun E=>nativeLabelledCycleKey r K E=C ∧ nativeCycleOutsideAcyclic r C E
    mapLaw (nativeConditionalFiniteLaw Q A hA) (nativeMaskedForestRead r C)=
      nativeAcyclicERForestLaw r C q hq h1 := by
  classical
  intro C Q A
  refine native_reference_acyclic_key_via_closed_kernel r K q hq h1 w hw hA
    (nativeAcyclicERForestLaw r C q hq h1) ?_
  intro F
  let Z := native_reference_closed_pins (univ : Finset (Fin r)) C.1 w
  have hZ := native_reference_closed_pins_positive (univ : Finset (Fin r)) C.1 w q hq h1
  have hC := native_reference_closed_pins_at_key r K w
  have hH := fun x : Finset (Fin r)→Bool=>fun hx : Z (fun e=>x e.val)=>
    native_reference_closed_pins_geometry univ C.1 (subset_univ _) w x
      (erTriangleFree_mono (subset_univ C.1) w hw) hC hx
  exact native_reference_closed_acyclic_masked_kernel r C q hq h1 Z F
    (fun x hx=>(hH x hx).1) (fun x hx=>(hH x hx).2) hZ

#print axioms native_reference_acyclic_key_conditional
end
end JSP960.CriticalQuery.FixedSample

