module

public import TrueFourCycleEffectiveRelativeCoreFixedGenerator
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalMatrix
public import BookPrivateCavityLocalLinks
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped Classical BigOperators 
noncomputable section

theorem effective_core_physical_transition_row (g : Graph) (T : Finset Offer)
    (hw : ∀ a∈T,Eligible g a) (h : ℝ) (z : CutEdge g→ℝ) (e : CutEdge g) :
    let C := physicalCatalog g T hw
    (physicalTransition g T hw h) z e=
      ∑ a∈C.offers e,h⁻¹*(z (C.left e a)+z (C.right e a)) := by
  intro C
  unfold physicalTransition
  rw [PrivateIncidence.transition_apply]
  unfold Catalog.toPrivateIncidence
  simp only [Finset.sum_map]
  change (∑ a∈(C.offers e).attach,(z (C.left e a.1)+z (C.right e a.1)))/h=_
  rw [Finset.sum_attach (C.offers e) (fun a=>z (C.left e a)+z (C.right e a))]
  rw [←Finset.mul_sum,div_eq_mul_inv,mul_comm]
  
theorem effective_core_fixed_row_physical (g : Graph) (T : Finset Offer)
    (hw : ∀ a∈T,Eligible g a) {h δ x : ℝ} (hh : 0<h) (hδ : 0≤δ) (hx : 0≤x)
    (z : CutEdge g→ℝ) (w : CutEdge g→CutFace T→ℝ)
    (hz : ∀ e,|z e|≤x) :
    let C := physicalCatalog g T hw
    (∀ e,((C.offers e).card:ℝ)≤2*h) →
    (∀ e a,a∈C.offers e → |w e a-h⁻¹|≤δ/h) →
    ∀ e,|(∑ a∈C.offers e,w e a*(z (C.left e a)+z (C.right e a)))-
      (physicalTransition g T hw h) z e|≤4*δ*x := by
  intro C hRow hW e
  rw [effective_core_physical_transition_row]
  exact effective_core_fixed_signed_generator_error (C.offers e) (w e)
    (fun a=>z (C.left e a)) (fun a=>z (C.right e a)) hh hδ hx (hRow e)
    (hW e) (fun a _=>hz _) (fun a _=>hz _)

#print axioms effective_core_fixed_row_physical
end
end JSP960.TrueFourCycle

