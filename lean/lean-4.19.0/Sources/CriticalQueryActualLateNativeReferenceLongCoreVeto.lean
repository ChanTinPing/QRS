module

public import CriticalQueryActualLateNativeReferenceLongCore
public import CriticalQueryReferenceVetoSparseNumeric
public import CriticalQueryActualLateNativeCyclicForestRefinement
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem native_conditioned_eventProb_ratio {X : Type*} [Fintype X]
    (P : FiniteLaw X) (A B : X→Prop) (hA : 0<eventProb P A) :
    eventProb (nativeConditionalFiniteLaw P A hA) B=
      eventProb P (fun x=>A x∧B x)/eventProb P A := by
  classical
  unfold eventProb at ⊢
  change (∑ x,if B x then (nativeConditionalFiniteLaw P A hA).mass x else 0)=
    eventProb P (fun x=>A x∧B x)/eventProb P A
  rw [←sum_filter]
  exact masked_tilted_event_probability P A B

theorem native_reference_TF_event_ratio (r : ℕ) (q : ℝ)
    (hq : 0<q) (h1 : q<1) (A : (Finset (Fin r)→Bool)→Prop) :
    let P := bitField (E:=Finset (Fin r)) q hq.le h1.le
    let F := erTriangleFree (univ : Finset (Fin r))
    eventProb (criticalReferenceTFLaw univ q hq h1) A=
      eventProb P (fun x=>F x∧A x)/eventProb P F := by
  classical
  intro P F
  have hF : 0<eventProb P F := eventProb_of_positive_atom P F (fun _=>false)
    (reference_zero_bits_triangle_free univ) (er_bit_atom_positive hq h1 _)
  change eventProb (nativeConditionalFiniteLaw P F hF) A=_
  exact native_conditioned_eventProb_ratio P F A hF

theorem native_reference_TF_denominator (r : ℕ) (q C : ℝ)
    (hq : 0<q) (h1 : q<1) (hR : 0<r) (hC : (r:ℝ)*q≤C) (hQ : q^3≤1/2)
    (hSmall : C^5/(r:ℝ)≤Real.exp (-(C^3)/3)/2) :
    Real.exp (-(C^3)/3)/2≤eventProb (bitField (E:=Finset (Fin r)) q hq.le h1.le)
      (erTriangleFree (univ : Finset (Fin r))) := by
  classical
  have ⟨hC₀,hE,_⟩ := er_veto_sparse_scalars r 0 q C hR hq.le h1.le hQ hC
  have hP := er_triangle_free_product_approx (univ : Finset (Fin r)) q hq.le h1.le
  simp only [card_univ,Fintype.card_fin] at hP
  linarith only [hC₀,hSmall,hE,(abs_le.mp hP).1]

theorem native_reference_labeled_long_core (r M : ℕ) (q γ : ℝ)
    (hq : 0<q) (h1 : q<1) (hSub : (r:ℝ)*q<1) (hγ : 0<γ)
    (hTF : γ≤eventProb (bitField (E:=Finset (Fin r)) q hq.le h1.le)
      (erTriangleFree (univ : Finset (Fin r)))) :
    let K := (range (M+1)).filter (fun l=>3≤l)
    let Q := nativeERResidualLabelledLaw r q hq h1
    eventProb Q (fun F=>¬nativeCycleOutsideAcyclic r (nativeLabelledCycleKey r K F) F)≤
      ((r:ℝ)*q)^(M+1)/(1-(r:ℝ)*q)/γ := by
  classical
  intro K Q
  let P := bitField (E:=Finset (Fin r)) q hq.le h1.le
  let TF := erTriangleFree (univ : Finset (Fin r))
  let A := fun F=>¬nativeCycleOutsideAcyclic r (nativeLabelledCycleKey r K F) F
  let u := nativeReferenceCycleBitsRead r
  have hQ : Q=mapLaw (criticalReferenceTFLaw univ q hq h1) u :=
    native_er_uniform_relabel_is_same_TF_law r q hq h1
  change eventProb Q A≤_
  rw [hQ,native_eventProb_mapLaw_pullback,native_reference_TF_event_ratio]
  have hA := eventProb_mono P (fun x=>TF x∧A (u x)) (A ∘ u) (fun _ h=>h.2)
  have hU := native_reference_long_core_before_veto r M q hq.le h1.le hSub
  exact (div_le_div_of_nonneg_right (hA.trans hU) (hγ.trans_le hTF).le).trans
    (div_le_div_of_nonneg_left (div_nonneg (by positivity) (sub_nonneg.mpr hSub.le)) hγ hTF)

#print axioms native_conditioned_eventProb_ratio
#print axioms native_reference_labeled_long_core
end
end JSP960.CriticalQuery.FixedSample

