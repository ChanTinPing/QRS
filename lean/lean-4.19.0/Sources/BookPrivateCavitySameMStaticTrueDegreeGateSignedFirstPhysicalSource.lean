module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstCandidate
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalRowK
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal Topology BigOperators
noncomputable section

theorem degree_gate_physical_first_source_resource (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (Z : CutEdge g→DegreeGateParameterJet) (Y : CutEdge g→CutFace T→DegreeGateParameterJet)
    (a h B D G X W : ℝ) (ha : a∈Icc (0:ℝ) 1) (hh : 0<h) (hB : 0≤B) (hD : 0≤D)
    (hX : 0≤X) (hW : 0≤W) (e : CutEdge g) :
    let C := physicalCatalog g T hw
    let H := degree_gate_physical_catalog_incident g T hw
    let A := (C.degreeGateIncidence H).transition h
    ((C.offers e).card:ℝ)/h≤G →
    (∀ q∈C.offers e,
      |Real.exp ((C.degreeGateParameterFaceExponent Z Y e q).v a)|≤B ∧
      |Real.exp ((C.degreeGateParameterFaceExponent Z Y e q).v a)-1|≤D) →
    (∀ e',|(Z e').d a|≤X) →
    (∀ e' q,q∈C.offers e'→ |(Y e' q).d a|≤W ∧ (Y e' q).v a≤1/2) →
    |(C.degreeGateParameterLogForce τ Z Y h e).d a+A (fun e'=>(Z e').d a) e|≤
      (2*(G*D+3/h))*X + (6*B*G)*W+3*B/h := by
  intro C H A hCount hBase hZ hY
  let k (q : CutFace T) : ℝ := if degreeGateAttenuated e.1 q.1 τ.1 then 1 else 0
  have hk (q : CutFace T) : 0≤k q ∧ a*k q≤1 := by
    unfold k
    split_ifs <;> simp [ha.2]
  have hBound := degree_gate_signed_catalog_first_resource C τ Z Y k a h X W B D 3 ha.1 hh hX hW hB e
    (fun q hq=>degree_gate_physical_weight_is_affine g T hw τ e q hq) (fun q _=>hk q)
    (degree_gate_physical_signed_gate_roster g T hw τ e) hBase hZ
    (fun q hq=>⟨hY _ q (H e q hq).1,hY _ q (H e q hq).2,hY e q hq⟩)
  unfold A
  rw [PrivateIncidence.transition_apply,degree_gate_incidence_sum]
  change |(C.degreeGateParameterLogForce τ Z Y h e).d a +
    ((∑ q∈(C.offers e).attach,((Z (C.left e q.1)).d a+(Z (C.right e q.1)).d a))/h)| ≤ _
  rw [Finset.sum_attach (C.offers e) (fun q=>(Z (C.left e q)).d a+(Z (C.right e q)).d a)]
  refine hBound.trans ?_
  have ha3 : a*3/h≤3/h := div_le_div_of_nonneg_right (by linarith only [ha.2]) hh.le
  calc
    _ = (2*X)*(((C.offers e).card:ℝ)/h*D + a*3/h)+6*W*B*(((C.offers e).card:ℝ)/h)+3*B/h := by ring
    _ ≤ _ := by
      have hD₁ := mul_le_mul_of_nonneg_right hCount hD
      have h1 := mul_le_mul_of_nonneg_left (add_le_add hD₁ ha3) (show 0≤2*X by positivity)
      have h2 := mul_le_mul_of_nonneg_left hCount (show 0≤6*W*B by positivity)
      nlinarith only [h1,h2]

theorem degree_gate_physical_first_source_hit (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (Z : CutEdge g→DegreeGateParameterJet) (Y : CutEdge g→CutFace T→DegreeGateParameterJet)
    (a h B X W : ℝ) (ha : a∈Icc (0:ℝ) 1) (hh : 0<h) (hB : 0≤B) (hW : 0≤W)
    (e : CutEdge g) (q : CutFace T) :
    let C := physicalCatalog g T hw
    q∈C.offers e →
    |Real.exp ((C.degreeGateParameterBranchExponent Z Y e q).v a)|≤B →
    (∀ e',|(Z e').d a|≤X) →
    (∀ e' q,q∈C.offers e'→ |(Y e' q).d a|≤W ∧ (Y e' q).v a≤1/2) →
    |(C.degreeGateParameterBody τ Z Y h e q).d a|≤ (2*B/h)*X+(4*B/h)*W+B/h := by
  intro C hq hBase hZ hY
  let H := degree_gate_physical_catalog_incident g T hw
  let k : ℝ := if degreeGateAttenuated e.1 q.1 τ.1 then 1 else 0
  have hk : 0≤k ∧ a*k≤1 ∧ k≤1 := by
    unfold k
    split_ifs <;> simp [ha.2]
  have hBound := degree_gate_signed_catalog_first_hit C τ Z Y a h X W B k ha.1 hh hW hB e q
    (degree_gate_physical_weight_is_affine g T hw τ e q hq) hk.1 hk.2.1 hBase hZ
    (hY _ q (H e q hq).1) (hY _ q (H e q hq).2)
  refine hBound.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right hk.2.2 _) hB) hh.le).trans_eq ?_)
  ring

end
end JSP960.BookPrivateCavity
