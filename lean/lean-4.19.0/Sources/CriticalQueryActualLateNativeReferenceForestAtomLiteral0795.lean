module

public import CriticalQueryActualLateNativeReferenceForestAtom0795
public import CriticalQueryActualLateNativeReferenceAcyclicFin
public import Mathlib.Data.Finset.Sort
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter SimpleGraph Predictable Poissonization Reference
open scoped Classical Topology
noncomputable section

private def atomRosterForestProb (r : ℕ) (U : Finset (Fin r))
    (d : DecidableEq (Fin r)) (q : ℝ) (hq : 0≤q) (h1 : q≤1) : ℝ :=
  letI := d
  eventProb (bitField (E:=↥(U.powersetCard 2)) q hq h1)
    (fun x=>(forestRosterBitGraph U x).IsAcyclic)

set_option maxHeartbeats 300000 in
theorem native_0795_reference_atom_literal (A ε : ℝ) (hA : 0≤A) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop,∀ (r M : ℕ) (K : Finset ℕ) (w : Finset (Fin r)→Bool) (q : ℝ)
      (hq : 0<q) (h1 : q<1), erTriangleFree (univ : Finset (Fin r)) w →
      let C := nativeLabelledCycleKey r K (nativeReferenceCycleBitsRead r w)
      let s := C.1.card
      let c := (r:ℝ)*q
      let i := ∑ m∈range (M-3),referenceCycleRate c (m+3)
      R/2≤(r:ℝ) → (s:ℝ)≤A*R^(41/100:ℝ) →
      R^(21/100:ℝ)≤(M:ℝ) → R^(-41/200:ℝ)/128≤1-c →
      C.2.card=2*s →
      (1-ε)*q^s*Real.exp (-c*(s:ℝ)-i) ≤
      eventProb (nativeERResidualLabelledLaw r q hq h1)
        (fun E=>nativeLabelledCycleKey r K E=C∧nativeCycleOutsideAcyclic r C E) := by
  filter_upwards [native_0795_reference_atom_from_roster A ε hA hε] with R h
  intro r M K w q hq h1 hTF C s c i hr hS hM hδ hCy
  refine h r M K w q hq h1 hTF hr hS hM hδ hCy ?_
  let U := (univ : Finset (Fin r)) \ C.1
  let k := U.card
  have hcard : (univ : Finset (Fin k)).card = k := by simp
  let e : ↥U ≃o ↥(univ : Finset (Fin k)) :=
    (U.orderIsoOfFin (show U.card=k from rfl)).symm.trans (univ.orderIsoOfFin hcard)
  have hh := native_reference_acyclic_roster_as_full_fin U k e q hq.le h1.le
  let d₁ : DecidableEq (Fin r) := (@Fin.instLinearOrder r).toDecidableEq
  let d₂ : DecidableEq (Fin r) := instDecidableEqFin r
  change atomRosterForestProb r U d₁ q hq.le h1.le = _ at hh
  unfold nativeFullForestProb at hh
  change atomRosterForestProb r U d₂ q hq.le h1.le = _
  exact (congrArg (fun D => atomRosterForestProb r U D q hq.le h1.le)
    (Subsingleton.elim d₂ d₁)).trans hh
#print axioms native_0795_reference_atom_literal
end
end JSP960.CriticalQuery.FixedSample
