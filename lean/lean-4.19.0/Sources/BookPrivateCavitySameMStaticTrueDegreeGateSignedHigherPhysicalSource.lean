module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedSecondCatalogue
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedThirdCatalogue
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedHigherCandidate
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalRowK
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal Topology BigOperators
noncomputable section

theorem degree_gate_physical_second_source_resource (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (Z : CutEdge g→DegreeGateParameterJet) (Y : CutEdge g→CutFace T→DegreeGateParameterJet)
    (a h B D G X W P Q : ℝ) (ha : a∈Icc (0:ℝ) 1) (hh : 0<h) (hB : 0≤B) (hD : 0≤D)
    (hX : 0≤X) (hW : 0≤W) (hP : 0≤P) (hQ : 0≤Q) (e : CutEdge g) :
    let C := physicalCatalog g T hw
    let H := degree_gate_physical_catalog_incident g T hw
    let A := (C.degreeGateIncidence H).transition h
    ((C.offers e).card:ℝ)/h≤G →
    (∀ q∈C.offers e,
      |Real.exp ((C.degreeGateParameterFaceExponent Z Y e q).v a)|≤B ∧
      |Real.exp ((C.degreeGateParameterFaceExponent Z Y e q).v a)-1|≤D) →
    (∀ e',|(Z e').dd a|≤X ∧ |(Z e').d a|≤P) →
    (∀ e' q,q∈C.offers e'→ |(Y e' q).dd a|≤W ∧ |(Y e' q).d a|≤Q ∧ (Y e' q).v a≤1/2) →
    |(C.degreeGateParameterLogForce τ Z Y h e).dd a+A (fun e'=>(Z e').dd a) e|≤
      (2*(G*D+3/h))*X + (6*B*G)*W+B*(G*(12*Q^2+(2*P+6*Q)^2)+(6*(2*P+6*Q))/h) := by
  intro C H A hCount hBase hZ hY
  let k (q : CutFace T) : ℝ := if degreeGateAttenuated e.1 q.1 τ.1 then 1 else 0
  have hk (q : CutFace T) : 0≤k q ∧ a*k q≤1 := by
    unfold k
    split_ifs <;> simp [ha.2]
  have hBound := degree_gate_signed_catalog_second_resource C τ Z Y k a h X W B D 3 P Q ha.1 hh hX hW hB hP hQ e
    (fun q hq=>degree_gate_physical_weight_is_affine g T hw τ e q hq) (fun q _=>hk q)
    (degree_gate_physical_signed_gate_roster g T hw τ e) hBase hZ
    (fun q hq i hi=>by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with (rfl|rfl|rfl)
      · exact hY _ q hq
      · exact hY _ q (H e q hq).1
      · exact hY _ q (H e q hq).2)
  unfold A
  rw [PrivateIncidence.transition_apply,degree_gate_incidence_sum]
  change |(C.degreeGateParameterLogForce τ Z Y h e).dd a +
    ((∑ q∈(C.offers e).attach,((Z (C.left e q.1)).dd a+(Z (C.right e q.1)).dd a))/h)| ≤ _
  rw [Finset.sum_attach (C.offers e) (fun q=>(Z (C.left e q)).dd a+(Z (C.right e q)).dd a)]
  refine hBound.trans ?_
  have ha3 : a*3/h≤3/h := div_le_div_of_nonneg_right (by linarith only [ha.2]) hh.le
  calc
    _ = (2*X)*(((C.offers e).card:ℝ)/h*D + a*3/h)+6*W*B*(((C.offers e).card:ℝ)/h)+B*((((C.offers e).card:ℝ)/h)*(12*Q^2+(2*P+6*Q)^2)+(6*(2*P+6*Q))/h) := by ring
    _ ≤ _ := by
      have hD₁ := mul_le_mul_of_nonneg_right hCount hD
      have h1 := mul_le_mul_of_nonneg_left (add_le_add hD₁ ha3) (show 0≤2*X by positivity)
      have h2 := mul_le_mul_of_nonneg_left hCount (show 0≤6*W*B by positivity)
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCount (show 0≤(12*Q^2+(2*P+6*Q)^2) by positivity)) hB
      nlinarith only [h1,h2,h3]

theorem degree_gate_physical_second_source_hit (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (Z : CutEdge g→DegreeGateParameterJet) (Y : CutEdge g→CutFace T→DegreeGateParameterJet)
    (a h B X W P Q : ℝ) (ha : a∈Icc (0:ℝ) 1) (hh : 0<h) (hB : 0≤B) (hW : 0≤W) (hP : 0≤P) (hQ : 0≤Q) 
    (e : CutEdge g) (q : CutFace T) :
    let C := physicalCatalog g T hw
    q∈C.offers e →
    |Real.exp ((C.degreeGateParameterBranchExponent Z Y e q).v a)|≤B →
    (∀ e',|(Z e').dd a|≤X ∧ |(Z e').d a|≤P) →
    (∀ e' q,q∈C.offers e'→ |(Y e' q).dd a|≤W ∧ |(Y e' q).d a|≤Q ∧ (Y e' q).v a≤1/2) →
    |(C.degreeGateParameterBody τ Z Y h e q).dd a|≤ (2*B/h)*X+(4*B/h)*W+(B/h)*((8*Q^2+(2*P+4*Q)^2)+(2*(2*P+4*Q))) := by
  intro C hq hBase hZ hY
  let H := degree_gate_physical_catalog_incident g T hw
  let k (r : CutFace T) : ℝ := if degreeGateAttenuated e.1 r.1 τ.1 then 1 else 0
  have hk : 0≤k q ∧ a*k q≤1 ∧ k q≤1 := by
    unfold k
    split_ifs <;> simp [ha.2]
  have hBound := degree_gate_signed_catalog_second_hit C τ Z Y k a h X W B P Q ha.1 hh hW hB hP hQ e q
    (degree_gate_physical_weight_is_affine g T hw τ e q hq) hk.1 hk.2.1 hBase hZ
    (fun g hg=>by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl
      · exact hY _ q (H e q hq).1
      · exact hY _ q (H e q hq).2)
  refine hBound.trans ?_
  have hm : (2*(2*P+4*Q))*(k q)≤(2*(2*P+4*Q)) := mul_le_of_le_one_right (by positivity) hk.2.2
  have hs : B*((8*Q^2+(2*P+4*Q)^2)+(2*(2*P+4*Q))*(k q))≤B*((8*Q^2+(2*P+4*Q)^2)+(2*(2*P+4*Q))) :=
    mul_le_mul_of_nonneg_left (add_le_add_right hm _) hB
  have hd := div_le_div_of_nonneg_right (add_le_add_right hs (B*(2*X+4*W))) hh.le
  convert hd using 1; ring
theorem degree_gate_physical_third_source_resource (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (Z : CutEdge g→DegreeGateParameterJet) (Y : CutEdge g→CutFace T→DegreeGateParameterJet)
    (a h B D G X W P Q P₂ Q₂ : ℝ) (ha : a∈Icc (0:ℝ) 1) (hh : 0<h) (hB : 0≤B) (hD : 0≤D)
    (hX : 0≤X) (hW : 0≤W) (hP : 0≤P) (hQ : 0≤Q) (hP₂ : 0≤P₂) (hQ₂ : 0≤Q₂) (e : CutEdge g) :
    let C := physicalCatalog g T hw
    let H := degree_gate_physical_catalog_incident g T hw
    let A := (C.degreeGateIncidence H).transition h
    ((C.offers e).card:ℝ)/h≤G →
    (∀ q∈C.offers e,
      |Real.exp ((C.degreeGateParameterFaceExponent Z Y e q).v a)|≤B ∧
      |Real.exp ((C.degreeGateParameterFaceExponent Z Y e q).v a)-1|≤D) →
    (∀ e',|(Z e').ddd a|≤X ∧ |(Z e').dd a|≤P₂ ∧ |(Z e').d a|≤P) →
    (∀ e' q,q∈C.offers e'→ |(Y e' q).ddd a|≤W ∧ |(Y e' q).dd a|≤Q₂ ∧ |(Y e' q).d a|≤Q ∧ (Y e' q).v a≤1/2) →
    |(C.degreeGateParameterLogForce τ Z Y h e).ddd a+A (fun e'=>(Z e').ddd a) e|≤
      (2*(G*D+3/h))*X + (6*B*G)*W+B*(G*(36*Q*Q₂+48*Q^3+3*(2*P+6*Q)*(2*P₂+6*Q₂+12*Q^2)+(2*P+6*Q)^3)+(9*((2*P₂+6*Q₂+12*Q^2)+(2*P+6*Q)^2))/h) := by
  intro C H A hCount hBase hZ hY
  let k (q : CutFace T) : ℝ := if degreeGateAttenuated e.1 q.1 τ.1 then 1 else 0
  have hk (q : CutFace T) : 0≤k q ∧ a*k q≤1 := by
    unfold k
    split_ifs <;> simp [ha.2]
  have hBound := degree_gate_signed_catalog_third_resource C τ Z Y k a h X W B D 3 P Q P₂ Q₂ ha.1 hh hX hW hB hP hQ hP₂ hQ₂ e
    (fun q hq=>degree_gate_physical_weight_is_affine g T hw τ e q hq) (fun q _=>hk q)
    (degree_gate_physical_signed_gate_roster g T hw τ e) hBase hZ
    (fun q hq i hi=>by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with (rfl|rfl|rfl)
      · exact hY _ q hq
      · exact hY _ q (H e q hq).1
      · exact hY _ q (H e q hq).2)
  unfold A
  rw [PrivateIncidence.transition_apply,degree_gate_incidence_sum]
  change |(C.degreeGateParameterLogForce τ Z Y h e).ddd a +
    ((∑ q∈(C.offers e).attach,((Z (C.left e q.1)).ddd a+(Z (C.right e q.1)).ddd a))/h)| ≤ _
  rw [Finset.sum_attach (C.offers e) (fun q=>(Z (C.left e q)).ddd a+(Z (C.right e q)).ddd a)]
  refine hBound.trans ?_
  have ha3 : a*3/h≤3/h := div_le_div_of_nonneg_right (by linarith only [ha.2]) hh.le
  calc
    _ = (2*X)*(((C.offers e).card:ℝ)/h*D + a*3/h)+6*W*B*(((C.offers e).card:ℝ)/h)+B*((((C.offers e).card:ℝ)/h)*(36*Q*Q₂+48*Q^3+3*(2*P+6*Q)*(2*P₂+6*Q₂+12*Q^2)+(2*P+6*Q)^3)+(9*((2*P₂+6*Q₂+12*Q^2)+(2*P+6*Q)^2))/h) := by ring
    _ ≤ _ := by
      have hD₁ := mul_le_mul_of_nonneg_right hCount hD
      have h1 := mul_le_mul_of_nonneg_left (add_le_add hD₁ ha3) (show 0≤2*X by positivity)
      have h2 := mul_le_mul_of_nonneg_left hCount (show 0≤6*W*B by positivity)
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCount (show 0≤(36*Q*Q₂+48*Q^3+3*(2*P+6*Q)*(2*P₂+6*Q₂+12*Q^2)+(2*P+6*Q)^3) by positivity)) hB
      nlinarith only [h1,h2,h3]

theorem degree_gate_physical_third_source_hit (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (Z : CutEdge g→DegreeGateParameterJet) (Y : CutEdge g→CutFace T→DegreeGateParameterJet)
    (a h B X W P Q P₂ Q₂ : ℝ) (ha : a∈Icc (0:ℝ) 1) (hh : 0<h) (hB : 0≤B) (hW : 0≤W) (hP : 0≤P) (hQ : 0≤Q) (hP₂ : 0≤P₂) (hQ₂ : 0≤Q₂) 
    (e : CutEdge g) (q : CutFace T) :
    let C := physicalCatalog g T hw
    q∈C.offers e →
    |Real.exp ((C.degreeGateParameterBranchExponent Z Y e q).v a)|≤B →
    (∀ e',|(Z e').ddd a|≤X ∧ |(Z e').dd a|≤P₂ ∧ |(Z e').d a|≤P) →
    (∀ e' q,q∈C.offers e'→ |(Y e' q).ddd a|≤W ∧ |(Y e' q).dd a|≤Q₂ ∧ |(Y e' q).d a|≤Q ∧ (Y e' q).v a≤1/2) →
    |(C.degreeGateParameterBody τ Z Y h e q).ddd a|≤ (2*B/h)*X+(4*B/h)*W+(B/h)*((24*Q*Q₂+32*Q^3+3*(2*P+4*Q)*(2*P₂+4*Q₂+8*Q^2)+(2*P+4*Q)^3)+(3*((2*P₂+4*Q₂+8*Q^2)+(2*P+4*Q)^2))) := by
  intro C hq hBase hZ hY
  let H := degree_gate_physical_catalog_incident g T hw
  let k (r : CutFace T) : ℝ := if degreeGateAttenuated e.1 r.1 τ.1 then 1 else 0
  have hk : 0≤k q ∧ a*k q≤1 ∧ k q≤1 := by
    unfold k
    split_ifs <;> simp [ha.2]
  have hBound := degree_gate_signed_catalog_third_hit C τ Z Y k a h X W B P Q P₂ Q₂ ha.1 hh hW hB hP hQ hP₂ hQ₂ e q
    (degree_gate_physical_weight_is_affine g T hw τ e q hq) hk.1 hk.2.1 hBase hZ
    (fun g hg=>by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl
      · exact hY _ q (H e q hq).1
      · exact hY _ q (H e q hq).2)
  refine hBound.trans ?_
  have hm : (3*((2*P₂+4*Q₂+8*Q^2)+(2*P+4*Q)^2))*(k q)≤(3*((2*P₂+4*Q₂+8*Q^2)+(2*P+4*Q)^2)) := mul_le_of_le_one_right (by positivity) hk.2.2
  have hs : B*((24*Q*Q₂+32*Q^3+3*(2*P+4*Q)*(2*P₂+4*Q₂+8*Q^2)+(2*P+4*Q)^3)+(3*((2*P₂+4*Q₂+8*Q^2)+(2*P+4*Q)^2))*(k q))≤B*((24*Q*Q₂+32*Q^3+3*(2*P+4*Q)*(2*P₂+4*Q₂+8*Q^2)+(2*P+4*Q)^3)+(3*((2*P₂+4*Q₂+8*Q^2)+(2*P+4*Q)^2))) :=
    mul_le_mul_of_nonneg_left (add_le_add_right hm _) hB
  have hd := div_le_div_of_nonneg_right (add_le_add_right hs (B*(2*X+4*W))) hh.le
  convert hd using 1; ring

end
end JSP960.BookPrivateCavity
