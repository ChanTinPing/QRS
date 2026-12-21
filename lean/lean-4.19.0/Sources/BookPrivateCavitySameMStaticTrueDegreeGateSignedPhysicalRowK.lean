module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalWeight
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset Set JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_physical_signed_gate_roster (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T) (e : CutEdge g) :
    let C := physicalCatalog g T hw
    (∑ q∈C.offers e,(if degreeGateAttenuated e.1 q.1 τ.1 then (1:ℝ) else 0))≤3 := by
  intro C
  let S := (C.offers e).filter (fun q=>degreeGateAttenuated e.1 q.1 τ.1)
  let R := T.filter (fun q=>e.1∈q.edges∧degreeGateAttenuated e.1 q τ.1)
  let f (q : {q // q∈S}) : {q // q∈R} :=
    ⟨q.1.1,mem_filter.mpr ⟨q.1.2,
      mem_faceEdges.mp ((mem_physicalCatalog g T hw q.1 e).mp (mem_filter.mp q.2).1),
      (mem_filter.mp q.2).2⟩⟩
  have hInj : Function.Injective f := by
    intro q q' h
    apply Subtype.ext
    apply Subtype.ext
    have hd : (f q).1=(f q').1 := congrArg (fun u : {q // q∈R}=>u.1) h
    exact hd
  have hCard := Fintype.card_le_of_injective f hInj
  simp only [Fintype.card_coe] at hCard
  have hK : S.card≤3 := hCard.trans (degree_gate_attenuation_row_card T e.1 τ.1)
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hK

end
end JSP960.BookPrivateCavity
