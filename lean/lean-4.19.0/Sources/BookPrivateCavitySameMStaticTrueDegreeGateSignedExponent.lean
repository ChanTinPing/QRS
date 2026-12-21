module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedHigherExact
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section
variable {E T : Type}

def degreeGateJetLinearDD (F : DegreeGateParameterJet) (a : ℝ) := F.dd a/(1-F.v a)
def degreeGateJetLinearDDD (F : DegreeGateParameterJet) (a : ℝ) := F.ddd a/(1-F.v a)

def degreeGateJetCorrDD (F : DegreeGateParameterJet) (a : ℝ) :=
  degreeGateLogDenomDD F.v F.d F.dd a-degreeGateJetLinearDD F a

def degreeGateJetCorrDDD (F : DegreeGateParameterJet) (a : ℝ) :=
  degreeGateLogDenomDDD F.v F.d F.dd F.ddd a-degreeGateJetLinearDDD F a

theorem degree_gate_signed_face_first_profile (C : Catalog (E:=E) (T:=T))
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet) (e : E) (q : T) (a : ℝ) :
    (C.degreeGateParameterFaceExponent Z Y e q).d a =
      (Z (C.left e q)).d a+(Z (C.right e q)).d a+
      degreeGateLogDenomD (Y (C.left e q) q).v (Y (C.left e q) q).d a+
      degreeGateLogDenomD (Y (C.right e q) q).v (Y (C.right e q) q).d a+
      degreeGateLogDenomD (Y e q).v (Y e q).d a := by
  simp only [Catalog.degreeGateParameterFaceExponent,Catalog.degreeGateParameterBranchExponent,
    DegreeGateParameterJet.add,DegreeGateParameterJet.neg,DegreeGateParameterJet.logOneSub]
  ring

theorem degree_gate_signed_face_second_profile (C : Catalog (E:=E) (T:=T))
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet) (e : E) (q : T) (a : ℝ) :
    (C.degreeGateParameterFaceExponent Z Y e q).dd a =
      (Z (C.left e q)).dd a+(Z (C.right e q)).dd a+
      degreeGateJetLinearDD (Y (C.left e q) q) a+degreeGateJetLinearDD (Y (C.right e q) q) a+
      degreeGateJetLinearDD (Y e q) a+
      (degreeGateJetCorrDD (Y (C.left e q) q) a+degreeGateJetCorrDD (Y (C.right e q) q) a+
        degreeGateJetCorrDD (Y e q) a) := by
  simp only [Catalog.degreeGateParameterFaceExponent,Catalog.degreeGateParameterBranchExponent,
    DegreeGateParameterJet.add,DegreeGateParameterJet.neg,DegreeGateParameterJet.logOneSub,degreeGateJetCorrDD]
  ring

theorem degree_gate_signed_face_third_profile (C : Catalog (E:=E) (T:=T))
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet) (e : E) (q : T) (a : ℝ) :
    (C.degreeGateParameterFaceExponent Z Y e q).ddd a =
      (Z (C.left e q)).ddd a+(Z (C.right e q)).ddd a+
      degreeGateJetLinearDDD (Y (C.left e q) q) a+degreeGateJetLinearDDD (Y (C.right e q) q) a+
      degreeGateJetLinearDDD (Y e q) a+
      (degreeGateJetCorrDDD (Y (C.left e q) q) a+degreeGateJetCorrDDD (Y (C.right e q) q) a+
        degreeGateJetCorrDDD (Y e q) a) := by
  simp only [Catalog.degreeGateParameterFaceExponent,Catalog.degreeGateParameterBranchExponent,
    DegreeGateParameterJet.add,DegreeGateParameterJet.neg,DegreeGateParameterJet.logOneSub,degreeGateJetCorrDDD]
  ring

theorem degree_gate_signed_branch_first_profile (C : Catalog (E:=E) (T:=T))
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet) (e : E) (q : T) (a : ℝ) :
    (C.degreeGateParameterBranchExponent Z Y e q).d a =
      (Z (C.left e q)).d a+(Z (C.right e q)).d a+
      degreeGateLogDenomD (Y (C.left e q) q).v (Y (C.left e q) q).d a+
      degreeGateLogDenomD (Y (C.right e q) q).v (Y (C.right e q) q).d a := by
  simp only [Catalog.degreeGateParameterBranchExponent,DegreeGateParameterJet.add,
    DegreeGateParameterJet.neg,DegreeGateParameterJet.logOneSub]
  ring

theorem degree_gate_signed_branch_second_profile (C : Catalog (E:=E) (T:=T))
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet) (e : E) (q : T) (a : ℝ) :
    (C.degreeGateParameterBranchExponent Z Y e q).dd a =
      (Z (C.left e q)).dd a+(Z (C.right e q)).dd a+
      degreeGateJetLinearDD (Y (C.left e q) q) a+degreeGateJetLinearDD (Y (C.right e q) q) a+
      (degreeGateJetCorrDD (Y (C.left e q) q) a+degreeGateJetCorrDD (Y (C.right e q) q) a) := by
  simp only [Catalog.degreeGateParameterBranchExponent,DegreeGateParameterJet.add,
    DegreeGateParameterJet.neg,DegreeGateParameterJet.logOneSub,degreeGateJetCorrDD]
  ring

theorem degree_gate_signed_branch_third_profile (C : Catalog (E:=E) (T:=T))
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet) (e : E) (q : T) (a : ℝ) :
    (C.degreeGateParameterBranchExponent Z Y e q).ddd a =
      (Z (C.left e q)).ddd a+(Z (C.right e q)).ddd a+
      degreeGateJetLinearDDD (Y (C.left e q) q) a+degreeGateJetLinearDDD (Y (C.right e q) q) a+
      (degreeGateJetCorrDDD (Y (C.left e q) q) a+degreeGateJetCorrDDD (Y (C.right e q) q) a) := by
  simp only [Catalog.degreeGateParameterBranchExponent,DegreeGateParameterJet.add,
    DegreeGateParameterJet.neg,DegreeGateParameterJet.logOneSub,degreeGateJetCorrDDD]
  ring

end
end JSP960.BookPrivateCavity
