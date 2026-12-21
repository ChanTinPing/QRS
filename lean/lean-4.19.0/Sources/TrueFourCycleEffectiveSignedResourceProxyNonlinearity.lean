module

public import TrueFourCycleEffectiveSignedResourceProxyProduct
public import TrueFourCycleEffectiveSignedResourceForcingBound
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix Set JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

/-- Normalized gate-product drift increment at one fixed phase. The
self-linear term comes from subtracting the derivative of the denominator
(the ordinary unbanned one-resource private survival). -/
def effectiveProxyGateRawIncrement (g : Graph) (T : Finset Offer) (hw : ∀ t∈T,Eligible g t)
    (D : ℝ) (α : ℝ→CutEdge g→CutFace T→ℝ) (s : ℝ)
    (Z : CutEdge g→CutFace T→ℝ) (x : EuclideanSpace ℝ (CutEdge g)) :
    EuclideanSpace ℝ (CutEdge g) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : CutEdge g=>ℝ)).symm
    (fun e=>∑ q : CutFace T,if e∈physicalFace g T hw q then
      (D⁻¹*α s e q)*((∏ f∈physicalFace g T hw q,(1+Z f q))-(1+x e)) else 0)

set_option maxHeartbeats 4600000 in
theorem effective_proxy_resource_nonlinearity
    (g : Graph) (T : Finset Offer) (hw : ∀ t∈T,Eligible g t)
    {D r : ℝ} (hD : 0<D) (hr : 0≤r) (hr₁ : r≤1)
    (α : ℝ→CutEdge g→CutFace T→ℝ) (s : ℝ)
    (Z : CutEdge g→CutFace T→ℝ) (x : EuclideanSpace ℝ (CutEdge g))
    (hZ : ∀ e q,e∈physicalFace g T hw q→|Z e q|≤r)
    (hα : ∀ e q,e∈physicalFace g T hw q→|α s e q|≤2)
    (hRows : ∀ e : CutEdge g,((edgeHitChoices T e.val).card:ℝ)≤2*D) :
    let W := effectiveMatrixCLM (I:=CutEdge g) (effectiveResourceWeightedMatrix g T hw D α s)
    let Y := (∑ q : CutFace T,∑ e∈physicalFace g T hw q,|Z e q-x e|)/D
    effectiveResourceL1 (effectiveProxyGateRawIncrement g T hw D α s Z x-W x)≤
      24*Y+36*r*effectiveResourceL1 x := by
  intro W Y
  let C := physicalCatalog g T hw
  let S := physicalFace g T hw
  let w := fun (e : CutEdge g) (q : CutFace T)=>D⁻¹*α s e q
  have hW (e : CutEdge g) (q : CutFace T) (he : e∈S q) : |w e q|≤2/D := by
    unfold w
    rw [abs_mul,abs_of_nonneg (by positivity),div_eq_mul_inv,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (hα e q he) (by positivity)
  have hCount (e : CutEdge g) :
      (((univ : Finset (CutFace T)).filter fun q=>e∈S q).card:ℝ)≤2*D := by
    have hEq : ((univ : Finset (CutFace T)).filter fun q=>e∈S q)=C.offers e := by
      ext q
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact (mem_physicalFace g T hw q e).trans (mem_physicalCatalog g T hw q e).symm
    rw [hEq,degree_gate_physical_offers_card_exact]
    exact hRows e
  have hL (e : CutEdge g) :
      (effectiveProxyGateRawIncrement g T hw D α s Z x-W x) e =
      ∑ q,if e∈S q then w e q*((∏ f∈S q,(1+Z f q))-1-(∑ f∈S q,x f)) else 0 := by
    rw [PiLp.sub_apply]
    have hEq : (effectiveProxyGateRawIncrement g T hw D α s Z x) e =
        ∑ q : CutFace T,if e∈S q then w e q*((∏ f∈S q,(1+Z f q))-(1+x e)) else 0 := rfl
    rw [hEq]
    rw [show W x e = D⁻¹*∑ q∈C.offers e,α s e q*(x (C.left e q)+x (C.right e q)) from
      effective_resource_weighted_row_apply g T hw D α s x e]
    rw [mul_sum]
    have hWsum : (∑ q∈C.offers e,D⁻¹*(α s e q*(x (C.left e q)+x (C.right e q)))) =
        ∑ q,if e∈S q then w e q*(x (C.left e q)+x (C.right e q)) else 0 := by
      rw [←sum_filter]
      have hEq : ((univ : Finset (CutFace T)).filter fun q=>e∈S q)=C.offers e := by
        ext q
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        exact (mem_physicalFace g T hw q e).trans (mem_physicalCatalog g T hw q e).symm
      rw [hEq]
      apply sum_congr rfl
      intro q _
      unfold w
      ring
    rw [hWsum,←sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    split_ifs with he
    · have hCh := cutCatalog_children T.attach (physicalFace g T hw) (physicalFace_card g T hw) e q he
      change (S q).erase e={C.left e q,C.right e q} ∧ C.left e q≠C.right e q at hCh
      have hSum : ∑ f∈S q,x f=x e+(x (C.left e q)+x (C.right e q)) := by
        have hDecomp := sum_erase_add (S q) (fun f=>x f) he
        rw [hCh.1,sum_insert (by simpa only [Finset.mem_singleton] using hCh.2),sum_singleton] at hDecomp
        linarith only [hDecomp]
      rw [hSum]
      ring
    · simp
  unfold effectiveResourceL1
  simp_rw [hL]
  exact effective_proxy_total_product_l1 S (physicalFace_card g T hw) (fun e=>x e) Z w
    hD hr hr₁ hZ hW hCount

#print axioms effective_proxy_resource_nonlinearity
end
end JSP960.TrueFourCycle
