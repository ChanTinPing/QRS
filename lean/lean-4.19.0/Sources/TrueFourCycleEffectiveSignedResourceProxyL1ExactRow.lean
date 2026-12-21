module

public import TrueFourCycleEffectiveSignedResourceProxyNativePhase
public import TrueFourCycleEffectiveSignedResourceProxyNonlinearity
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 4300000 in
theorem effective_proxy_gate_raw_row (g : Graph) (T : Finset Offer) (hw : ∀ t∈T,Eligible g t)
    (D : ℝ) (α : ℝ→CutEdge g→CutFace T→ℝ) (u : ℝ) (Z : CutEdge g→CutFace T→ℝ)
    (z : EuclideanSpace ℝ (CutEdge g)) (e : CutEdge g) :
    let C := physicalCatalog g T hw
    effectiveProxyGateRawIncrement g T hw D α u Z z e =
      ∑ q∈C.offers e,(D⁻¹*α u e q)*
        ((1+Z e q)*(1+Z (C.left e q) q)*(1+Z (C.right e q) q)-(1+z e)) := by
  intro C
  let S := physicalFace g T hw
  change (∑ q : CutFace T,if e∈S q then
    (D⁻¹*α u e q)*((∏ f∈S q,(1+Z f q))-(1+z e)) else 0)=_
  rw [←sum_filter]
  have hF : ((univ : Finset (CutFace T)).filter fun q=>e∈S q)=C.offers e := by
    ext q
    simp only [mem_filter,mem_univ,true_and]
    exact (mem_physicalFace g T hw q e).trans (mem_physicalCatalog g T hw q e).symm
  rw [hF]
  apply sum_congr rfl
  intro q hq
  have he : e∈S q := (mem_physicalFace g T hw q e).mpr ((mem_physicalCatalog g T hw q e).mp hq)
  have H := cutCatalog_children T.attach S (physicalFace_card g T hw) e q he
  change (S q).erase e={C.left e q,C.right e q} ∧ C.left e q≠C.right e q at H
  rw [←mul_prod_erase _ _ he,H.1,prod_insert (by simpa using H.2),Finset.prod_singleton]
  ring

theorem effective_proxy_l1_forcing_triangle {I : Type*} [Fintype I]
    (w f h : EuclideanSpace ℝ I) {A B : ℝ}
    (hA : effectiveResourceL1 (w-f)≤A) (hB : effectiveResourceL1 h≤B) :
    effectiveResourceL1 (f-w-h)≤A+B := by
  have H : f-w-h=-(w-f)+(-h) := by abel
  rw [H]
  exact (effective_resource_l1_add _ _).trans
    (by simpa only [effective_resource_l1_neg] using add_le_add hA hB)

#print axioms effective_proxy_gate_raw_row
end
end JSP960.TrueFourCycle
