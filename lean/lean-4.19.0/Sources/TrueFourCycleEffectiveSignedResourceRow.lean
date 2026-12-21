module

public import TrueFourCycleEffectiveSignedResourceNativeWeight
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix Set JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 3100000 in
/-- Accounting in each resource row; its two siblings are genuine physical
edges of the same triangle, not two copies of a link coordinate. -/
theorem effective_resource_weighted_row_apply (g : Graph) (T : Finset Offer)
    (hw : ∀ t∈T,Eligible g t) (D : ℝ) (α : ℝ→CutEdge g→CutFace T→ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (CutEdge g)) (e : CutEdge g) :
    let C := physicalCatalog g T hw
    (effectiveMatrixCLM (I:=CutEdge g) (effectiveResourceWeightedMatrix g T hw D α t)) f e =
      D⁻¹*∑ q∈C.offers e, (α t e q)*(f (C.left e q)+f (C.right e q)) := by
  intro C
  let test : CutEdge g→CutFace T→Prop := fun j q=>
    e∈physicalFace g T hw q ∧ j∈physicalFace g T hw q ∧ j≠e
  have hrow (q : CutFace T) :
      (∑ j, if test j q then α t e q*f j else 0) =
      if q∈C.offers e then (α t e q)*(f (C.left e q)+f (C.right e q)) else 0 := by
    by_cases he : e∈physicalFace g T hw q
    · have he' : q∈C.offers e :=
        (mem_physicalCatalog g T hw q e).mpr ((mem_physicalFace g T hw q e).mp he)
      have hCh := cutCatalog_children T.attach (physicalFace g T hw) (physicalFace_card g T hw) e q he
      change (physicalFace g T hw q).erase e={C.left e q,C.right e q} ∧
        C.left e q≠C.right e q at hCh
      rw [if_pos he']
      calc
        _ = ∑ j∈(physicalFace g T hw q).erase e,α t e q*f j := by
          rw [←Finset.sum_filter]
          congr 1
          ext j
          simp [test,he,and_comm]
        _ = _ := by
          rw [hCh.1,sum_insert (by simpa only [Finset.mem_singleton] using hCh.2),sum_singleton,mul_add]
    · have he' : q∉C.offers e := fun hb=>
        he ((mem_physicalFace g T hw q e).mpr ((mem_physicalCatalog g T hw q e).mp hb))
      simp [test,he,he']
  rw [eucOperator_expand]
  simp only [effective_euclidean_matrix_entry,effectiveResourceWeightedMatrix,
    mul_assoc,←Finset.mul_sum,Finset.sum_mul,ite_mul,zero_mul]
  change D⁻¹*(∑ j,∑ q,if test j q then α t e q*f j else 0)=_
  rw [Finset.sum_comm]
  simp_rw [hrow]
  rw [←Finset.sum_filter]
  have hF : (Finset.univ : Finset (CutFace T)).filter (fun q=>q∈C.offers e)=C.offers e := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hF]

theorem effective_resource_native_row_normalized (g : Graph) (T : Finset Offer)
    (hw : ∀ t∈T,Eligible g t) (D : ℝ) (s : ℝ) (hs : s∈Set.Icc 0 (degreeGateNormHorizon D))
    (f : EuclideanSpace ℝ (CutEdge g)) (e : CutEdge g) :
    let C := physicalCatalog g T hw
    ∀ K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ),
      let H := extendMap K
      let t := degreeGateTime D s
      (effectiveMatrixCLM (I:=CutEdge g)
        (effectiveResourceWeightedMatrix g T hw D (effectiveResourceClampedWeight C K D) s)) f e =
      ∑ q∈C.offers e, privateOmittedTriple C H e q t/(D*(Real.exp (-s))^2*C.survive H e t)*
        (f (C.left e q)+f (C.right e q)) := by
  intro C K H t
  rw [effective_resource_weighted_row_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [effective_resource_weight_in_window C K D hs]
  unfold effectiveResourceGateWeight privateOmittedTriple
  simp only [mul_div_assoc,mul_assoc,div_eq_mul_inv,_root_.mul_inv_rev]
  ring

#print axioms effective_resource_weighted_row_apply
#print axioms effective_resource_native_row_normalized
end
end JSP960.TrueFourCycle
