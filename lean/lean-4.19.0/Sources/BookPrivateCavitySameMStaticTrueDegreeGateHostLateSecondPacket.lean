module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostLateSecondNumbers
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalSecondResidual
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFaceBounds
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 1100000 in
theorem degree_gate_physical_late_second_packet (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (Z : CutFace T→CutEdge g→DegreeGateParameterJet)
    (Y : CutFace T→CutEdge g→CutFace T→DegreeGateParameterJet)
    (h s K ζ : ℝ) (hh : 1≤h) (hs : 0≤s) (hsK : s≤K) (hK : 1≤K) (hζ : 1/h≤ζ) :
    let C := physicalCatalog g T hw
    let f := fun τ i=>(Z τ i).d 0
    let a := fun (e : CutEdge g) (q τ : CutFace T)=>if degreeGateAttenuated e.1 q.1 τ.1 then (1:ℝ) else 0
    (∀ i,|((C.offers i).card:ℝ)/h-1|≤ζ ∧ ((C.offers i).card:ℝ)≤2*h) →
    (∀ τ i,|f τ i|≤K/h) →
    (∀ i,(∑ τ,|f τ i|)≤K*h ∧ (∑ τ,|(Z τ i).dd 0|)≤K) →
    (∀ i q,q∈C.offers i→
      (∑ τ,|(Y τ i q).d 0|)≤K ∧ (∑ τ,|(Y τ i q).dd 0|)≤K/h ∧
      ∀ τ, |(Y τ i q).v 0|≤K*ζ ∧ (Y τ i q).v 0≤1/2 ∧ |(Y τ i q).d 0|≤K/h ∧
      |(Y τ i q).dd 0|≤K/h ∧ |(Y τ i q).d 0+(s/h)*a i q τ|≤(K/h)*(K*ζ)) →
    (∀ e q,q∈C.offers e→∀ τ,
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).v 0)|≤2 ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).v 0)-1|≤K*ζ) →
    (∀ i j,|(∑ τ,f τ i*f τ j)-(if i=j then 2*s^2 else 0)|≤100*K^9*ζ) →
    (∀ i j,(i=j ∨ (i≠j ∧ ∃ q : CutFace T,i.1∈q.1.edges ∧ j.1∈q.1.edges)) →
      |(∑ τ,f τ i*degreeGateIncWeight τ.1 j.1)-(if i=j then 0 else s)|≤42*K^5*ζ) →
    ∀ e q,q∈C.offers e →
      |(∑ τ,C.degreeGateZeroSecondCandidate (Z τ) (Y τ) e q (a e q τ))+4*s+4*s^2|≤1400*K^9*ζ := by
  intro C f a hRows hF hSum hY hExp hCov hRestricted e q hq
  let l := C.left e q
  let r := C.right e q
  let b := fun τ=>C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hk : 0≤K := zero_le_one.trans hK
  have hz : 0≤ζ := (one_div_pos.mpr hh0).le.trans hζ
  have hKL : 0≤K/h := by positivity
  have hInc := degree_gate_physical_catalog_incident g T hw e q hq
  have hTriangle := degree_gate_physical_triangle_labelled g T hw e q hq
  have hlr : l≠r := hTriangle.2.2.2
  have hl : l.1∈q.1.edges := by
    apply List.mem_toFinset.mp
    rw [hTriangle.1]
    exact mem_insert_of_mem (mem_insert_self _ _)
  have hr : r.1∈q.1.edges := by
    apply List.mem_toFinset.mp
    rw [hTriangle.1]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hQ (i : CutEdge g) (hi : i∈[l,r,e]) : q∈C.offers i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact hInc.1
    · exact hInc.2
    · exact hq
  have hAbs (i : CutEdge g) (hi : i∈[l,r,e]) (τ : CutFace T) := (hY i q (hQ i hi)).2.2 τ
  have hNum := degree_gate_late_second_numbers h s K ζ hh0 hs hsK hK hζ

  have hLL : |∑ τ,degreeGateIncWeight τ.1 l.1*(Z τ l).d 0|≤42*K^5*ζ := by
    have H := hRestricted l l (Or.inl rfl)
    rw [ite_eq_left rfl,sub_zero] at H
    simpa only [f,mul_comm] using H
  have hRR : |∑ τ,degreeGateIncWeight τ.1 r.1*(Z τ r).d 0|≤42*K^5*ζ := by
    have H := hRestricted r r (Or.inl rfl)
    rw [ite_eq_left rfl,sub_zero] at H
    simpa only [f,mul_comm] using H
  have hLR : |(∑ τ,degreeGateIncWeight τ.1 l.1*(Z τ r).d 0)-s|≤42*K^5*ζ := by
    have H := hRestricted r l (Or.inr ⟨hlr.symm,q,hr,hl⟩)
    rw [ite_eq_right hlr.symm] at H
    simpa only [f,mul_comm] using H
  have hRL : |(∑ τ,degreeGateIncWeight τ.1 r.1*(Z τ l).d 0)-s|≤42*K^5*ζ := by
    have H := hRestricted l r (Or.inr ⟨hlr,q,hl,hr⟩)
    rw [ite_eq_right hlr] at H
    simpa only [f,mul_comm] using H
  have hMain := degree_gate_physical_second_main_sharp g T hw Z Y e q hq h s ζ (2*h) (K*ζ)
    (K/h) K (100*K^9*ζ) (42*K^5*ζ) hh0 hs (by positivity) hk hKL hRows
    (fun i _ τ=>hF τ i) (fun i hi=>(hY i q (hQ i hi)).1)
    (fun i hi τ=>⟨(hAbs i hi τ).1,(hAbs i hi τ).2.1,(hAbs i hi τ).2.2.1,(hAbs i hi τ).2.2.2.2⟩)
    (by simpa only [ite_eq_left rfl,pow_two] using! hCov l l)
    (by simpa only [ite_eq_left rfl,pow_two] using! hCov r r)
    (by simpa only [ite_eq_right hlr,sub_zero] using hCov l r)
    hLL hRR hLR hRL
  have hMain' := hMain.trans hNum.1
  let d := fun τ=>degreeGateLogDenomD (Y τ l q).v (Y τ l q).d 0+
    degreeGateLogDenomD (Y τ r q).v (Y τ r q).d 0+degreeGateLogDenomD (Y τ e q).v (Y τ e q).d 0
  have hDen := degree_gate_first_three_denom_profiles univ
    (fun τ=>Y τ l q) (fun τ=>Y τ r q) (fun τ=>Y τ e q) 0 (K/h) K (K*ζ)
    hKL (by positivity)
    (fun τ _=>⟨(hAbs l (by simp) τ).1,(hAbs r (by simp) τ).1,(hAbs e (by simp) τ).1,
      (hAbs l (by simp) τ).2.1,(hAbs r (by simp) τ).2.1,(hAbs e (by simp) τ).2.1⟩)
    (fun τ _=>⟨(hAbs l (by simp) τ).2.2.1,(hAbs r (by simp) τ).2.2.1,(hAbs e (by simp) τ).2.2.1⟩)
    (hY l q hInc.1).1 (hY r q hInc.2).1 (hY e q hq).1
  have hEq (τ : CutFace T) : (b τ).d 0=f τ l+f τ r+d τ := by
    rw [degree_gate_signed_face_first_profile]
    dsimp [b,d,l,r,f]
    ring
  have hSup (τ : CutFace T) : |(b τ).d 0|≤8*(K/h) := by
    rw [hEq]
    have hD : |d τ|≤6*(K/h) := (hDen.1 τ (mem_univ _)).1
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hF τ l) (hF τ r))) hD)).trans_eq (by ring)
  have hMix : (∑ τ,|(b τ).d 0|)≤8*K*h := by
    simp_rw [hEq]
    have hD : (∑ τ,|d τ|)≤6*K := hDen.2
    have hB := degree_gate_finite_sum_abs_add univ _ _ (degree_gate_finite_sum_abs_add univ _ _
      (hSum l).1 (hSum r).1) hD
    exact hB.trans (by nlinarith only [mul_le_mul_of_nonneg_left hh hk])
  have hY2 (i : CutEdge g) (hi : i∈[l,r,e]) :
      (∑ τ,|(Y τ i q).d 0|)≤K ∧ (∑ τ,|(Y τ i q).dd 0|)≤K/h ∧
      ∀ τ,(Y τ i q).v 0≤1/2 ∧ |(Y τ i q).d 0|≤8*(K/h) ∧ |(Y τ i q).dd 0|≤K/h := by
    obtain ⟨hM,hU,hB⟩ := hY i q (hQ i hi)
    exact ⟨hM,hU,fun τ=>⟨(hB τ).2.1,(hB τ).2.2.1.trans (by linarith [hKL]),(hB τ).2.2.2.1⟩⟩
  have hFinish := degree_gate_physical_second_candidate_finish g T hw Z Y e q hq s (8*(K/h)) (8*K*h)
    K (2*h) 2 (K*ζ) (1000*K^9*ζ) (K/h) K (by positivity) (by norm_num) (by positivity) hKL hk
    (fun τ=>hExp e q hq τ) hSup hMix (fun i _=>⟨(hSum i).2,(hRows i).2⟩) hY2 hMain'
  exact hFinish.trans hNum.2.1

end
end JSP960.BookPrivateCavity
