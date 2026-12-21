module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedExponent
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section
variable {E T : Type}

theorem degree_gate_signed_face_first_bound (C : Catalog (E:=E) (T:=T))
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet)
    (e : E) (q : T) (a P Q : ℝ) (hQ : 0≤Q)
    (hZ : ∀ g,|(Z g).d a|≤P)
    (hY : ∀ g∈[e,C.left e q,C.right e q],|(Y g q).d a|≤Q ∧ (Y g q).v a≤1/2) :
    |(C.degreeGateParameterFaceExponent Z Y e q).d a|≤2*P+6*Q := by
  let l := C.left e q
  let r := C.right e q
  let d := fun g=>degreeGateLogDenomD (Y g q).v (Y g q).d a
  have h (g : E) (hg : g∈[e,l,r]) : |d g|≤2*Q :=
    degree_gate_jet_denom_first_bound (Y g q) a Q hQ (hY g hg).1 (hY g hg).2
  rw [degree_gate_signed_face_first_profile]
  change |(Z l).d a+(Z r).d a+d l+d r+d e|≤_
  have H := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (hZ l) (hZ r))) (h l (by simp)))) (h r (by simp)))) (h e (by simp)))
  exact H.trans_eq (by ring)

theorem degree_gate_signed_branch_first_bound (C : Catalog (E:=E) (T:=T))
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet)
    (e : E) (q : T) (a P Q : ℝ) (hQ : 0≤Q)
    (hZ : ∀ g,|(Z g).d a|≤P)
    (hY : ∀ g∈[C.left e q,C.right e q],|(Y g q).d a|≤Q ∧ (Y g q).v a≤1/2) :
    |(C.degreeGateParameterBranchExponent Z Y e q).d a|≤2*P+4*Q := by
  let l := C.left e q
  let r := C.right e q
  let d := fun g=>degreeGateLogDenomD (Y g q).v (Y g q).d a
  have h (g : E) (hg : g∈[l,r]) : |d g|≤2*Q :=
    degree_gate_jet_denom_first_bound (Y g q) a Q hQ (hY g hg).1 (hY g hg).2
  rw [degree_gate_signed_branch_first_profile]
  change |(Z l).d a+(Z r).d a+d l+d r|≤_
  have H := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (hZ l) (hZ r))) (h l (by simp)))) (h r (by simp)))
  exact H.trans_eq (by ring)

theorem degree_gate_signed_face_second_bound (C : Catalog (E:=E) (T:=T))
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet)
    (e : E) (q : T) (a P Q W : ℝ) (hQ : 0≤Q) (hW : 0≤W)
    (hZ : ∀ g,|(Z g).dd a|≤P)
    (hY : ∀ g∈[e,C.left e q,C.right e q],|(Y g q).dd a|≤Q ∧ |(Y g q).d a|≤W ∧ (Y g q).v a≤1/2) :
    |(C.degreeGateParameterFaceExponent Z Y e q).dd a|≤2*P+6*Q+12*W^2 := by
  let l := C.left e q
  let r := C.right e q
  let d g := degreeGateJetLinearDD (Y g q) a
  let c g := degreeGateJetCorrDD (Y g q) a
  have h (g : E) (hg : g∈[e,l,r]) : |d g|≤2*Q :=
    degree_gate_jet_denom_linear_bound _ _ _ _ hQ (hY g hg).1 (hY g hg).2.2
  have hc (g : E) (hg : g∈[e,l,r]) : |c g|≤4*W^2 :=
    degree_gate_jet_denom_second_correction _ _ _ hW (hY g hg).2.1 (hY g hg).2.2
  rw [degree_gate_signed_face_second_profile]
  change |(Z l).dd a+(Z r).dd a+d l+d r+d e+(c l+c r+c e)|≤_
  have H := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hZ l) (hZ r))) (h l (by simp))))
      (h r (by simp)))) (h e (by simp))))
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hc l (by simp)) (hc r (by simp)))) (hc e (by simp)))))
  exact H.trans_eq (by ring)

end
end JSP960.BookPrivateCavity
