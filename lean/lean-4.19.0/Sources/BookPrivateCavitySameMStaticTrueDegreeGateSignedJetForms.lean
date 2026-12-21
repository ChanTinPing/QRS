module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterForce
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterFlatten
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section

def degreeGateParameterAffineExp (k : ℝ) (F : DegreeGateParameterJet) : DegreeGateParameterJet :=
  (DegreeGateParameterJet.affine 1 (-k)).mul F.exp

theorem degree_gate_parameter_affineExp_value (k : ℝ) (F : DegreeGateParameterJet) (a : ℝ) :
    (degreeGateParameterAffineExp k F).v a=(1-a*k)*Real.exp (F.v a) := by
  unfold degreeGateParameterAffineExp DegreeGateParameterJet.affine DegreeGateParameterJet.mul
    DegreeGateParameterJet.exp
  ring

theorem degree_gate_parameter_affineExp_first (k : ℝ) (F : DegreeGateParameterJet) (a : ℝ) :
    (degreeGateParameterAffineExp k F).d a =
      Real.exp (F.v a)*((1-a*k)*F.d a-k) := by
  unfold degreeGateParameterAffineExp DegreeGateParameterJet.affine DegreeGateParameterJet.mul
    DegreeGateParameterJet.exp
  ring

theorem degree_gate_parameter_affineExp_second (k : ℝ) (F : DegreeGateParameterJet) (a : ℝ) :
    (degreeGateParameterAffineExp k F).dd a =
      Real.exp (F.v a)*((1-a*k)*(F.dd a+(F.d a)^2)-2*k*F.d a) := by
  unfold degreeGateParameterAffineExp DegreeGateParameterJet.affine DegreeGateParameterJet.mul
    DegreeGateParameterJet.exp
  ring

theorem degree_gate_parameter_affineExp_third (k : ℝ) (F : DegreeGateParameterJet) (a : ℝ) :
    (degreeGateParameterAffineExp k F).ddd a =
      Real.exp (F.v a)*((1-a*k)*(F.ddd a+3*F.d a*F.dd a+(F.d a)^3)-3*k*(F.dd a+(F.d a)^2)) := by
  unfold degreeGateParameterAffineExp DegreeGateParameterJet.affine DegreeGateParameterJet.mul
    DegreeGateParameterJet.exp
  ring

theorem DegreeGateParameterJet.exp_add (F G : DegreeGateParameterJet) :
    (F.add G).exp=F.exp.mul G.exp := by
  cases F
  cases G
  simp only [add,exp,mul,Real.exp_add]
  congr 1 <;> funext a <;> ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

namespace JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section
variable {E T : Type} [DecidableEq T]

def Catalog.degreeGateParameterBranchExponent (C : Catalog (E:=E) (T:=T))
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet) (e : E) (q : T) :
    DegreeGateParameterJet :=
  let l := C.left e q
  let r := C.right e q
  ((Z l).add (Z r)).add (((Y l q).logOneSub.add (Y r q).logOneSub).neg)

def Catalog.degreeGateParameterFaceExponent (C : Catalog (E:=E) (T:=T))
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet) (e : E) (q : T) :
    DegreeGateParameterJet :=
  (C.degreeGateParameterBranchExponent Z Y e q).add (Y e q).logOneSub.neg

theorem degree_gate_parameter_face_form (C : Catalog (E:=E) (T:=T)) (τ : T)
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet) (h : ℝ) (e : E) (q : T) :
    (C.degreeGateParameterBody τ Z Y h e q).mul (Y e q).logOneSub.neg.exp =
      (DegreeGateParameterJet.const h⁻¹).mul
        ((C.degreeGateParameterWeight τ e q).mul (C.degreeGateParameterFaceExponent Z Y e q).exp) := by
  unfold Catalog.degreeGateParameterFaceExponent Catalog.degreeGateParameterBody
    Catalog.degreeGateParameterBranchExponent
  rw [DegreeGateParameterJet.exp_add,DegreeGateParameterJet.mul_assoc,DegreeGateParameterJet.mul_assoc]

end
end JSP960.BookPrivateCavity
