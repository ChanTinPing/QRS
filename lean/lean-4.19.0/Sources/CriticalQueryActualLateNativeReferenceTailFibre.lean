module

public import CriticalQueryActualLateNativeTailKernel
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeConditionalFiniteLaw {X : Type*} [Fintype X] (P : FiniteLaw X)
    (A : X→Prop) (hA : 0<eventProb P A) : FiniteLaw X where
  mass := tiltedMass P (vetoWeight A)
  nonneg x := by
    apply tiltedMass_nonneg _ _ (fun _=>by unfold vetoWeight; split <;> norm_num) _ x
    rw [mean_vetoWeight]
    exact hA
  total := by apply tiltedMass_sum; rw [mean_vetoWeight]; exact hA.ne'

theorem nativeConditionalFiniteLaw_event {X : Type*} [Fintype X] [DecidableEq X]
    (P : FiniteLaw X) (A : X→Prop) (hA : 0<eventProb P A) (F : Finset X) :
    ∑ x∈F,(nativeConditionalFiniteLaw P A hA).mass x=
      eventProb P (fun x=>A x∧x∈F)/eventProb P A := by
  classical
  have h : F=univ.filter (fun x=>x∈F) := by ext; simp
  dsimp only [nativeConditionalFiniteLaw]
  nth_rw 1 [h]
  exact masked_tilted_event_probability _ _ _

set_option maxHeartbeats 1400000 in
theorem native_reference_first_empty_fibre_tail_is_exact
    (R : Finset V) (W K T j k : ℕ) (hW : R.card≤W+2) (hj : j≤T) (hT : T≤R.card)
    (x : Finset V→Bool) (hTF : erTriangleFree R x)
    (hStop : firstLateEmpty K T (refMacroCountPath R W T x)=some j)
    (q : ℝ) (hq : 0<q) (hq' : q<1)
    (f : Fin k↪V)
    (hf : (univ : Finset (Fin k)).map f=(R \ (referenceActionState R (fun _=>True) x j).found)) :
    let U := R \ (referenceActionState R (fun _=>True) x j).found
    let p := bitField (E:=Finset V) q hq.le hq'.le
    let A (y : Finset V→Bool) := referenceActionTape R (fun _=>True) j y=
      referenceActionTape R (fun _=>True) j x ∧ firstLateEmpty K T (refMacroCountPath R W T y)=some j
    ∃ hPos : 0<eventProb p (fun y=>A y∧erTriangleFree R y),
      mapLaw (nativeConditionalFiniteLaw p (fun y=>A y∧erTriangleFree R y) hPos)
        (fun y=>readEnumerationPairs f (literalInducedPairs (referenceRosterGraph U y) U))=
        nativeERResidualOrdinalLaw k q hq hq' := by
  classical
  dsimp only
  let U := R \ (referenceActionState R (fun _=>True) x j).found
  let p := bitField (E:=Finset V) q hq.le hq'.le
  let A (y : Finset V→Bool) := referenceActionTape R (fun _=>True) j y=
    referenceActionTape R (fun _=>True) j x ∧ firstLateEmpty K T (refMacroCountPath R W T y)=some j
  let g (y : Finset V→Bool) := readEnumerationPairs f (literalInducedPairs (referenceRosterGraph U y) U)
  have hPos : 0<eventProb p (fun y=>A y∧erTriangleFree R y) :=
    eventProb_of_positive_atom p _ x ⟨⟨rfl,hStop⟩,hTF⟩ (er_bit_atom_positive hq hq' _)
  refine ⟨hPos,?_⟩
  apply eqLaw_of_mass
  funext E
  have h := reference_first_late_empty_canonical_remainder R W K T j hW hj hT x hTF hStop q hq hq'
    f hf (fun y=>y=E)
  dsimp only at h
  let H := ({E} : Finset (Finset (Fin k×Fin k)))
  have hE₁ : (mapLaw (nativeConditionalFiniteLaw p (fun y=>A y∧erTriangleFree R y) hPos) g).mass E=
      eventProb p (fun y=>A y∧erTriangleFree R y∧g y=E)/eventProb p (fun y=>A y∧erTriangleFree R y) := by
    rw [←sum_singleton (f:=fun w=>(mapLaw (nativeConditionalFiniteLaw p (fun y=>A y∧erTriangleFree R y) hPos) g).mass w)]
    unfold mapLaw
    rw [eventMass_pushMass]
    rw [nativeConditionalFiniteLaw_event]
    simp only [mem_singleton,Finset.mem_filter,Finset.mem_univ,true_and]
    have hh : (fun y=>(A y∧erTriangleFree R y)∧g y=E)=(fun y=>A y∧erTriangleFree R y∧g y=E) := by
      funext y
      exact propext and_assoc
    rw [hh]
  have hE₂ : (nativeERResidualOrdinalLaw k q hq hq').mass E=
      eventProb (bitField (E:=Finset (Fin k)) q hq.le hq'.le)
        (fun y=>erTriangleFree univ y∧literalInducedPairs (referenceRosterGraph (univ : Finset (Fin k)) y) univ=E)/
      eventProb (bitField (E:=Finset (Fin k)) q hq.le hq'.le) (erTriangleFree univ) := by
    simpa only [H,sum_singleton,mem_singleton] using native_er_residual_ordinal_exact_mass k q hq hq' H
  rw [hE₁,hE₂]
  exact h

#print axioms native_reference_first_empty_fibre_tail_is_exact
end
end JSP960.CriticalQuery.FixedSample
