module

public import CriticalQueryActualLateNativeReferenceForestExteriorLower
public import CriticalQueryActualLateNativeReferenceCyclicAtom
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph Predictable Poissonization Reference
open scoped Classical
noncomputable section

set_option maxHeartbeats 1500000 in
/-- A labelled reference Janossy atom, before imposing any shape on its
pinned component. The roster isomorphism is a separate exact identity. -/
theorem native_reference_cyclic_atom_lower_of_roster
    (r L : ℕ) (hr : 3≤r) (K : Finset ℕ) (w : Finset (Fin r)→Bool) (q : ℝ)
    (hq : 0<q) (h1 : q<1) (hc : (r:ℝ)*q<1) (hw : erTriangleFree (univ : Finset (Fin r)) w) :
    let C := nativeLabelledCycleKey r K (nativeReferenceCycleBitsRead r w)
    let U := (univ : Finset (Fin r))\C.1
    let k := U.card
    let s := (C.1.card:ℝ)
    let F := C.2.card/2
    let c := (r:ℝ)*q
    let e := 2/(k:ℝ)^2+(1/2+Real.exp (1/6))/(r:ℝ)+c^(L+4)/(1-c)
    let i := ∑ m∈range L,referenceCycleRate c (m+3)
    2≤k →
    (eventProb (bitField (E:=↥(U.powersetCard 2)) q hq.le h1.le)
      (fun x=>(forestRosterBitGraph U x).IsAcyclic)=
      eventProb (bitField (E:=Finset (Fin k)) q hq.le h1.le)
        (fun x=>(referenceRosterGraph (univ : Finset (Fin k)) x).IsAcyclic)) →
    q^F*Real.exp (-c*s-c*s*q/(1-q)-i-e)≤
    eventProb (nativeERResidualLabelledLaw r q hq h1)
      (fun E=>nativeLabelledCycleKey r K E=C∧nativeCycleOutsideAcyclic r C E) := by
  intro C U k s F c e i hk hRoster
  have hA := native_reference_cyclic_atom_acyclic_factor r K q hq h1 w hw
  dsimp only at hA
  rw [hA,hRoster]
  let T := eventProb (bitField (E:=Finset (Fin r)) q hq.le h1.le)
    (erTriangleFree (univ : Finset (Fin r)))
  let H := eventProb (bitField (E:=Finset (Fin k)) q hq.le h1.le)
    (fun x=>(referenceRosterGraph (univ : Finset (Fin k)) x).IsAcyclic)
  let P := eventProb (bitField (E:={e : Finset (Fin r) // e∉nativeCoreHoleEdges univ C.1}) q hq.le h1.le)
    (native_reference_closed_pins univ C.1 w)
  change q^F*Real.exp (-c*s-c*s*q/(1-q)-i-e)≤H*P/T
  have hkr : k≤r := by dsimp only [k]; simpa [Fintype.card_fin] using card_le_univ U
  have hP := native_reference_cycle_key_pin_exp_lower r K w q hq.le h1
  have hH : Real.exp (-i-e)≤H/T :=
    reference_forest_veto_ratio_against_censored_intensity r k L hr hk hkr q hq h1 hc
  have hM := mul_le_mul hH hP (by positivity : 0≤q^F*Real.exp (-c*s-c*s*q/(1-q))) (div_nonneg (eventProb_nonneg _ _) (eventProb_nonneg _ _) : 0≤H/T)
  change Real.exp (-i-e)*(q^F*Real.exp (-c*s-c*s*q/(1-q)))≤(H/T)*P at hM
  rw [show -c*s-c*s*q/(1-q)-i-e=(-i-e)+(-c*s-c*s*q/(1-q)) by ring,Real.exp_add]
  calc
    _=Real.exp (-i-e)*(q^F*Real.exp (-c*s-c*s*q/(1-q))) := by ring
    _≤_ := hM.trans_eq (by rw [div_mul_eq_mul_div])

#print axioms native_reference_cyclic_atom_lower_of_roster
end
end JSP960.CriticalQuery.FixedSample
