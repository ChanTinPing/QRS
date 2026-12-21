module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedHigherExact
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedTypedFirstDirect
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalWeight
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

def Catalog.degreeGateZeroSecondCandidate {E T : Type} (C : Catalog (E:=E) (T:=T))
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet) (e : E) (q : T) (k : ℝ) : ℝ :=
  let X := C.degreeGateParameterFaceExponent Z Y e q
  Real.exp (X.v 0)*(2*k*X.d 0-(X.d 0)^2-X.dd 0)+(Z (C.left e q)).dd 0+(Z (C.right e q)).dd 0

set_option maxHeartbeats 600000 in
theorem degree_gate_physical_zero_second_sum_source (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q)
    (Z : CutFace T→CutEdge g→DegreeGateParameterJet) (Y : CutFace T→CutEdge g→CutFace T→DegreeGateParameterJet)
    (h s G W D : ℝ) (hh : 0<h) (hs : 0≤s) (hD : 0≤D) (e : CutEdge g) :
    let C := physicalCatalog g T hw
    let H := degree_gate_physical_catalog_incident g T hw
    let A := (C.degreeGateIncidence H).transition h
    let k : CutFace T→CutFace T→ℝ := fun q τ=>if degreeGateAttenuated e.1 q.1 τ.1 then 1 else 0
    ((C.offers e).card:ℝ)/h≤G→|((C.offers e).card:ℝ)/h-1|≤W→
    (∀ q∈C.offers e,
      |(∑ τ,C.degreeGateZeroSecondCandidate (Z τ) (Y τ) e q (k q τ))+4*s+4*s^2|≤D)→
    |(∑ τ,(C.degreeGateParameterLogForce τ (Z τ) (Y τ) h e).dd 0)+
        A (fun i=>∑ τ,(Z τ i).dd 0) e+4*s+4*s^2|≤G*D+(4*s+4*s^2)*W := by
  intro C H A k hG hW hBound
  let P := fun q τ=>C.degreeGateZeroSecondCandidate (Z τ) (Y τ) e q (k q τ)
  let v := fun q τ=>Real.exp ((C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).v 0)
  let f := fun q τ=>let X:=C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q
    v q τ*(2*k q τ*X.d 0-(X.d 0)^2-X.dd 0)
  let l := fun q τ=>(Z τ (C.left e q)).dd 0+(Z τ (C.right e q)).dd 0
  have hForce (τ : CutFace T) : (C.degreeGateParameterLogForce τ (Z τ) (Y τ) h e).dd 0=
      (∑ q∈C.offers e,f q τ)/h := by
    rw [degree_gate_signed_face_second_exact C τ (Z τ) (Y τ) (fun q=>k q τ) h 0 e
      (fun q hq=>degree_gate_physical_weight_is_affine g T hw τ e q hq)]
    rw [←sum_neg_distrib]
    congr 2
    funext q
    dsimp [f,v]
    ring
  have hLin (τ : CutFace T) : A (fun i=>(Z τ i).dd 0) e=(∑ q∈C.offers e,l q τ)/h := by
    unfold A
    rw [PrivateIncidence.transition_apply,degree_gate_incidence_sum]
    change (∑ q∈(C.offers e).attach,l q.1 τ)/h=_
    rw [sum_attach (C.offers e) (fun q=>l q τ)]
  have hS : (∑ τ,(C.degreeGateParameterLogForce τ (Z τ) (Y τ) h e).dd 0)+
        A (fun i=>∑ τ,(Z τ i).dd 0) e=(∑ q∈C.offers e,∑ τ,P q τ)/h := by
    have hZ : (fun i=>∑ τ,(Z τ i).dd 0)=(∑ τ : CutFace T,fun i=>(Z τ i).dd 0) := by
      funext i
      rw [Finset.sum_apply]
    rw [hZ,map_sum,Finset.sum_apply]
    rw [←sum_add_distrib]
    simp_rw [hForce,hLin,←add_div,←sum_add_distrib]
    rw [←sum_div,sum_comm]
    congr 2
    funext q
    apply sum_congr rfl
    intro τ _
    dsimp [P,Catalog.degreeGateZeroSecondCandidate,f,v,l]
    ring
  rw [hS]
  let b := 4*s+4*s^2
  have hA : (∑ q∈C.offers e,∑ τ,P q τ)/h+4*s+4*s^2 =
    (∑ q∈C.offers e,((∑ τ,P q τ)+b))/h+b*(1-((C.offers e).card:ℝ)/h) := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    dsimp [b]; ring
  rw [hA]
  have hC : |(∑ q∈C.offers e,((∑ τ,P q τ)+b))/h|≤G*D := by
    rw [abs_div,abs_of_nonneg hh.le]
    have hD' (q : CutFace T) (hq : q∈C.offers e) : |(∑ τ,P q τ)+b|≤D := by
      have h := hBound q hq
      have hEq : (∑ τ,P q τ)+b=(∑ τ,P q τ)+4*s+4*s^2 := by dsimp [b]; ring
      rw [hEq]
      exact h
    have hTot : (∑ q∈C.offers e,|(∑ τ,P q τ)+b|)≤((C.offers e).card:ℝ)*D := by
      simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hD'
    refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans hTot) hh.le).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hG hD
  have hB : |b*(1-((C.offers e).card:ℝ)/h)|≤(4*s+4*s^2)*W := by
    rw [abs_mul,abs_of_nonneg (by dsimp [b]; positivity),abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hW (by dsimp [b]; positivity)
  exact (abs_add_le _ _).trans (add_le_add hC hB)

end
end JSP960.BookPrivateCavity
