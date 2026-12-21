module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedJetForms
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedDenomCorrections
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T]

theorem degree_gate_signed_face_first_exact (C : Catalog (E:=E) (T:=T)) (τ : T)
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet) (k : T→ℝ)
    (h a : ℝ) (e : E)
    (hW : ∀ q∈C.offers e,C.degreeGateParameterWeight τ e q=DegreeGateParameterJet.affine 1 (-k q)) :
    let X := C.degreeGateParameterFaceExponent Z Y e
    (C.degreeGateParameterLogForce τ Z Y h e).d a =
      -(∑ q∈C.offers e,Real.exp ((X q).v a)*((1-a*k q)*(X q).d a-k q))/h := by
  intro X
  change (∑ q∈C.offers e,-(((C.degreeGateParameterBody τ Z Y h e q).mul
    (Y e q).logOneSub.neg.exp).d a))=_
  rw [Finset.sum_neg_distrib,neg_div,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  rw [degree_gate_parameter_face_form C τ,hW q hq]
  change ((DegreeGateParameterJet.const h⁻¹).mul
    (degreeGateParameterAffineExp (k q) (X q))).d a=_
  simp only [DegreeGateParameterJet.mul,DegreeGateParameterJet.const,zero_mul,mul_zero,zero_add,
     degree_gate_parameter_affineExp_first]
  ring

theorem degree_gate_signed_child_first_exact (C : Catalog (E:=E) (T:=T)) (τ : T)
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet) (k : T→ℝ)
    (h a : ℝ) (e : E) (q : T)
    (hW : C.degreeGateParameterWeight τ e q=DegreeGateParameterJet.affine 1 (-k q)) :
    let X := C.degreeGateParameterBranchExponent Z Y e
    (C.degreeGateParameterBody τ Z Y h e q).d a=Real.exp ((X q).v a)*((1-a*k q)*(X q).d a-k q)/h := by
  intro X
  have hEq : C.degreeGateParameterBody τ Z Y h e q =
    (DegreeGateParameterJet.const h⁻¹).mul (degreeGateParameterAffineExp (k q) (X q)) := by
    unfold Catalog.degreeGateParameterBody degreeGateParameterAffineExp X Catalog.degreeGateParameterBranchExponent
    rw [hW]
  rw [hEq]
  simp only [DegreeGateParameterJet.mul,DegreeGateParameterJet.const,zero_mul,mul_zero,zero_add,
     degree_gate_parameter_affineExp_first]
  ring


end
end JSP960.BookPrivateCavity
