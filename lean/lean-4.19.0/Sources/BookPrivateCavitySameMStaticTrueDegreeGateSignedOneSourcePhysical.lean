module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstExact
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedDenomCorrections
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedExponent
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedOneMarkBudgets
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedOneCandidate
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstPhysicalSource
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 850000 in
theorem degree_gate_physical_signed_one_source (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (Z : CutEdge g→DegreeGateParameterJet) (Y : CutEdge g→CutFace T→DegreeGateParameterJet)
    (a h R B D M : ℝ) (ha : a∈Set.Icc 0 1) (hh : 0<h) (hR : 0≤R) (hB : 0≤B) (hD : 0≤D) :
    let C := physicalCatalog g T hw
    let H := degree_gate_physical_catalog_incident g T hw
    let I := C.degreeGateIncidence H
    let z := fun e=>(Z e).d a
    let y := fun i : C.GateMark=>(Y i.1.1 i.1.2).d a
    let A := I.transition h
    (∀ e,((C.offers e).card:ℝ)≤R)→(∀ e : CutEdge g,e.1∈τ.1.edges→|z e|≤M)→
    (∀ i : C.GateMark,(Y i.1.1 i.1.2).v a≤1/2)→
    (∀ i : C.GateMark,
      let f := Real.exp ((C.degreeGateParameterFaceExponent Z Y i.1.1 i.1.2).v a)
      let b := Real.exp ((C.degreeGateParameterBranchExponent Z Y i.1.1 i.1.2).v a)
      |f|≤B ∧ |f-1|≤D ∧ |b|≤B)→
    (∑ e,|(C.degreeGateParameterLogForce τ Z Y h e).d a+A z e|)≤
      ((3*R*D+9)*(∑ e,|z e|)+14*B*(∑ i,|y i|)+9*R*M+6*B*R)/h ∧
    (∑ i : C.GateMark,|(C.degreeGateParameterBody τ Z Y h i.1.1 i.1.2).d a|)≤
      (B*(3*R*(∑ e,|z e|)+12*(∑ i,|y i|)+6*R))/h := by
  intro C H I z y A hRow hSpecial hY hBounds
  let K (i : C.GateMark) : ℝ := if degreeGateAttenuated i.1.1.1 i.1.2.1 τ.1 then 1 else 0
  let E (i : C.GateMark) := C.degreeGateParameterFaceExponent Z Y i.1.1 i.1.2
  let F (i : C.GateMark) := Real.exp ((E i).v a)*((1-a*K i)*(E i).d a-K i)
  let q (i : C.GateMark) := z (I.left i)+z (I.right i)-F i
  let s (i : C.GateMark) := |z (I.left i)|+|z (I.right i)|
  let d (i : C.GateMark) := degreeGateLogDenomD (Y i.1.1 i.1.2).v (Y i.1.1 i.1.2).d a
  have hd (i : C.GateMark) : |d i|≤2*|y i| :=
    degree_gate_jet_denom_linear_bound _ _ (Y i.1.1 i.1.2) a (abs_nonneg _) le_rfl (hY i)
  have hK (i : C.GateMark) : 0≤K i ∧ a*K i≤1 := by dsimp only [K]; split_ifs <;> simp [ha.2]
  have hCandidate (i : C.GateMark) :
      |q i|≤(D+K i)*s i+B*(2*|y (I.leftMark i)|+2*|y (I.rightMark i)|+2*|y i|)+B*K i := by
    have heq : (E i).d a=z (I.left i)+z (I.right i)+d (I.leftMark i)+d (I.rightMark i)+d i :=
      degree_gate_signed_face_first_profile C Z Y i.1.1 i.1.2 a
    have h := degree_gate_signed_one_candidate_log a (K i) (Real.exp ((E i).v a))
      (z (I.left i)) (z (I.right i)) (d (I.leftMark i)) (d (I.rightMark i)) (d i) B D
      ha.1 ha.2 (hK i).1 (hK i).2 hB (hBounds i).1 (hBounds i).2.1
    have hQ : q i=z (I.left i)+z (I.right i)-Real.exp ((E i).v a)*
        ((1-a*K i)*(z (I.left i)+z (I.right i)+d (I.leftMark i)+d (I.rightMark i)+d i)-K i) := by
      dsimp only [q,F]; rw [heq]
    rw [hQ]
    exact h.trans (add_le_add_right (add_le_add_left
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hd _) (hd _)) (hd _)) hB) _) _)
  have hHit (i : C.GateMark) :
      |(C.degreeGateParameterBody τ Z Y h i.1.1 i.1.2).d a|≤
        B*(s i+2*|y (I.leftMark i)|+2*|y (I.rightMark i)|+K i)/h := by
    rw [degree_gate_signed_child_first_exact C τ Z Y
      (fun q=>if degreeGateAttenuated i.1.1.1 q.1 τ.1 then 1 else 0) h a i.1.1 i.1.2
      (degree_gate_physical_weight_is_affine g T hw τ i.1.1 i.1.2 i.2)]
    let Q := C.degreeGateParameterBranchExponent Z Y i.1.1 i.1.2
    change |Real.exp (Q.v a)*((1-a*K i)*Q.d a-K i)/h|≤_
    have heq : Q.d a=z (I.left i)+z (I.right i)+d (I.leftMark i)+d (I.rightMark i) :=
      degree_gate_signed_branch_first_profile C Z Y i.1.1 i.1.2 a
    rw [heq,abs_div,abs_of_nonneg hh.le]
    apply div_le_div_of_nonneg_right _ hh.le
    exact (degree_gate_signed_one_candidate_hit a (K i) (Real.exp (Q.v a))
      (z (I.left i)) (z (I.right i)) (d (I.leftMark i)) (d (I.rightMark i)) B
      ha.1 (hK i).1 (hK i).2 hB (hBounds i).2.2).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add (add_le_add_left (hd _) _) (hd _)) _) hB)
  have hb := degree_gate_physical_one_mark_budgets g T hw τ (fun e=>|z e|) R M hR hSpecial
    (fun _=>abs_nonneg _) hRow
  have hyB := hb.2.2.2 (fun i=>|y i|) (fun _=>abs_nonneg _)
  have hSumK := hb.2.2.1
  have hSumL : (∑ i : C.GateMark,|q i|)≤(3*R*D+9)*(∑ e,|z e|)+14*B*(∑ i,|y i|)+9*R*M+6*B*R := by
    refine (sum_le_sum (fun i _=>hCandidate i)).trans ?_
    have hEq : (∑ i : C.GateMark,((D+K i)*s i+B*(2*|y (I.leftMark i)|+2*|y (I.rightMark i)|+2*|y i|)+B*K i)) =
        D*(∑ i,s i)+(∑ i,K i*s i)+2*B*(∑ i,(|y (I.leftMark i)|+|y (I.rightMark i)|+|y i|))+B*(∑ i,K i) := by
      simp only [sum_add_distrib,add_mul,mul_add,←mul_sum]
      ring
    rw [hEq]
    have H₁ := mul_le_mul_of_nonneg_left hb.1 hD
    have H₂ := hb.2.1
    have H₃ := mul_le_mul_of_nonneg_left hyB.2 (by positivity : 0≤2*B)
    have H₄ := mul_le_mul_of_nonneg_left hSumK hB
    nlinarith only [H₁,H₂,H₃,H₄]
  have hRowEq (e : CutEdge g) : (C.degreeGateParameterLogForce τ Z Y h e).d a+A z e=
      (∑ i∈I.faces e,q i)/h := by
    rw [degree_gate_signed_face_first_exact C τ Z Y
      (fun q=>if degreeGateAttenuated e.1 q.1 τ.1 then 1 else 0) h a e
      (fun q hq=>degree_gate_physical_weight_is_affine g T hw τ e q hq),PrivateIncidence.transition_apply]
    let f (j : CutFace T) := Real.exp ((C.degreeGateParameterFaceExponent Z Y e j).v a)*
      ((1-a*(if degreeGateAttenuated e.1 j.1 τ.1 then 1 else 0))*(C.degreeGateParameterFaceExponent Z Y e j).d a-
      (if degreeGateAttenuated e.1 j.1 τ.1 then 1 else 0))
    have hFrow : (∑ i∈I.faces e,F i)=∑ j∈C.offers e,f j := by
      unfold I
      rw [degree_gate_incidence_sum C H e F]
      exact sum_attach (C.offers e) f
    change -(∑ j∈C.offers e,f j)/h+(∑ i∈I.faces e,(z (I.left i)+z (I.right i)))/h=_
    simp only [q,sum_sub_distrib,sub_div,hFrow]
    ring
  constructor
  · simp_rw [hRowEq,abs_div,abs_of_nonneg hh.le,←sum_div]
    apply div_le_div_of_nonneg_right _ hh.le
    refine (sum_le_sum (fun e _=>abs_sum_le_sum_abs q (I.faces e))).trans ?_
    rw [←degree_gate_finite_mark_partition C H (fun i=>|q i|)]
    exact hSumL
  · refine (sum_le_sum (fun i _=>hHit i)).trans ?_
    rw [←sum_div]
    apply div_le_div_of_nonneg_right _ hh.le
    rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ hB
    simp only [sum_add_distrib,←mul_sum]
    have H₅ := hyB.1
    rw [sum_add_distrib] at H₅
    linarith only [hb.1,H₅,hSumK]

end
end JSP960.BookPrivateCavity
