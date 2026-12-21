module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMarkFubini
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedOneTypedChildren
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_physical_one_mark_budgets (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T) (b : CutEdge g→ℝ) (R B : ℝ)
    (hR : 0≤R) (hB : ∀ i : CutEdge g,i.1∈τ.1.edges→b i≤B) (hb : ∀ i,0≤b i)
    (hRow : ∀ i : CutEdge g,((physicalCatalog g T hw).offers i).card≤R) :
    let C := physicalCatalog g T hw
    let H := degree_gate_physical_catalog_incident g T hw
    let I := C.degreeGateIncidence H
    let S := fun i=>b (I.left i)+b (I.right i)
    let k := fun i : C.GateMark=>if degreeGateAttenuated i.1.1.1 i.1.2.1 τ.1 then (1:ℝ) else 0
    (∑ i,S i)≤3*R*(∑ i,b i) ∧ (∑ i,k i*S i)≤9*(∑ i,b i)+9*R*B ∧ (∑ i,k i)≤6*R ∧
    ∀ f : C.GateMark→ℝ,(∀ i,0≤f i)→
      (∑ i,(f (I.leftMark i)+f (I.rightMark i)))≤6*(∑ i,f i) ∧
      (∑ i,(f (I.leftMark i)+f (I.rightMark i)+f i))≤7*(∑ i,f i) := by
  intro C H I S k
  have ha := degree_gate_physical_one_typed_children g T hw τ b R B hR hB hb hRow
  have hk := degree_gate_fixed_gate_actual_total g T hw τ R hR hRow
  refine ⟨?_,?_,?_,?_⟩
  · rw [degree_gate_finite_mark_partition C H S]
    simp_rw [degree_gate_incidence_sum]
    have he (e : CutEdge g) : (∑ q∈(C.offers e).attach,S ⟨(e,q.1),q.2⟩)=
        ∑ q∈C.offers e,(b (C.left e q)+b (C.right e q)) :=
      sum_attach (C.offers e) (fun q=>b (C.left e q)+b (C.right e q))
    simpa only [he] using ha.1
  · rw [degree_gate_finite_mark_partition C H (fun i=>k i*S i)]
    simp_rw [degree_gate_incidence_sum]
    have he (e : CutEdge g) : (∑ q∈(C.offers e).attach,k ⟨(e,q.1),q.2⟩*S ⟨(e,q.1),q.2⟩)=
        ∑ q∈C.offers e,(if degreeGateAttenuated e.1 q.1 τ.1 then (1:ℝ) else 0)*
          (b (C.left e q)+b (C.right e q)) :=
      sum_attach (C.offers e) (fun q=>(if degreeGateAttenuated e.1 q.1 τ.1 then (1:ℝ) else 0)*
          (b (C.left e q)+b (C.right e q)))
    simpa only [he] using ha.2
  · rw [degree_gate_finite_mark_partition C H k]
    simp_rw [degree_gate_incidence_sum]
    have he (e : CutEdge g) : (∑ q∈(C.offers e).attach,k ⟨(e,q.1),q.2⟩)=
        ∑ q∈C.offers e,if degreeGateAttenuated e.1 q.1 τ.1 then (1:ℝ) else 0 :=
      sum_attach (C.offers e) (fun q=>if degreeGateAttenuated e.1 q.1 τ.1 then (1:ℝ) else 0)
    simpa only [he] using hk
  · intro f hf
    have hl := degree_gate_physical_mark_same_offer_l1 g T hw I.leftMark (fun _=>rfl) f hf
    have hr := degree_gate_physical_mark_same_offer_l1 g T hw I.rightMark (fun _=>rfl) f hf
    have hTwo : (∑ i,(f (I.leftMark i)+f (I.rightMark i)))≤6*(∑ i,f i) := by
      rw [sum_add_distrib]
      exact (add_le_add hl hr).trans_eq (by ring)
    refine ⟨hTwo,?_⟩
    rw [sum_add_distrib]
    exact (add_le_add_right hTwo _).trans_eq (by ring)

end
end JSP960.BookPrivateCavity
