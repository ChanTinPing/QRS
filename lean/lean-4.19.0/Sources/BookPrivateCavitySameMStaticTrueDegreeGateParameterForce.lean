module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterNormalized
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterLogJoint
public import BookPrivateCavitySameMStaticTrueDegreeGateClampedODE
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal Classical BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

def Catalog.degreeGateParameterBody (C : Catalog (E:=E) (T:=T)) (τ : T)
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet)
    (h : ℝ) (e : E) (q : T) : DegreeGateParameterJet :=
  let l := C.left e q
  let r := C.right e q
  let exponent := ((Z l).add (Z r)).add (((Y l q).logOneSub.add (Y r q).logOneSub).neg)
  (DegreeGateParameterJet.const h⁻¹).mul ((C.degreeGateParameterWeight τ e q).mul exponent.exp)

def Catalog.degreeGateParameterLogForce (C : Catalog (E:=E) (T:=T)) (τ : T)
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet)
    (h : ℝ) (e : E) : DegreeGateParameterJet :=
  DegreeGateParameterJet.affineSum 1 (C.offers e) fun q=>
    ((C.degreeGateParameterBody τ Z Y h e q).mul ((Y e q).logOneSub.neg.exp)).neg

omit [Fintype E] [Fintype T] in
theorem degree_gate_parameter_weight_value (C : Catalog (E:=E) (T:=T)) (τ : T)
    (a : ℝ) (ha : a∈Icc (0:ℝ) 1) (e : E) (q : T) :
    (C.degreeGateParameterWeight τ e q).v a=C.degreeGateChildWeight τ (.ofReal a) e q := by
  have hA : ENNReal.ofReal a≤1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ha.2
  have hR : (1-ENNReal.ofReal a).toReal=1-a := by
    rw [ENNReal.toReal_sub_of_le hA ENNReal.one_ne_top,ENNReal.toReal_one,ENNReal.toReal_ofReal ha.1]
  simp only [Catalog.degreeGateParameterWeight,DegreeGateParameterJet.mul,Catalog.degreeGateChildWeight,
    DegreeGateParameterJet.affine]
  rw [hR]
  split_ifs <;> ring

omit [Fintype E] [Fintype T] in
theorem degree_gate_parameter_body_value (C : Catalog (E:=E) (T:=T)) (τ : T)
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet)
    (a h : ℝ) (ha : a∈Icc (0:ℝ) 1) (e : E) (q : T)
    (hY : ∀ e,(Y e q).v a<1) :
    (C.degreeGateParameterBody τ Z Y h e q).v a =
      C.degreeGateChildWeight τ (.ofReal a) e q/h *
        cavityChildWeight ((Z (C.left e q)).v a) ((Z (C.right e q)).v a)
          ((Y (C.left e q) q).v a) ((Y (C.right e q) q).v a) := by
  simp only [Catalog.degreeGateParameterBody,DegreeGateParameterJet.mul,DegreeGateParameterJet.const,
    degree_gate_parameter_weight_value C τ a ha,DegreeGateParameterJet.exp,DegreeGateParameterJet.add,
    DegreeGateParameterJet.neg,DegreeGateParameterJet.logOneSub,cavityChildWeight]
  rw [Real.exp_add,Real.exp_neg,Real.exp_add (Real.log _) (Real.log _),Real.exp_log (sub_pos.mpr (hY _)),
    Real.exp_log (sub_pos.mpr (hY _))]
  ring

omit [Fintype E] [Fintype T] in
theorem degree_gate_parameter_logForce_value (C : Catalog (E:=E) (T:=T)) (τ : T)
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet)
    (a h : ℝ) (ha : a∈Icc (0:ℝ) 1) (e : E)
    (hY : ∀ e q,(Y e q).v a<1) :
    (C.degreeGateParameterLogForce τ Z Y h e).v a =
      1-(∑ q∈C.offers e, C.degreeGateChildWeight τ (.ofReal a) e q *
        cavityFaceWeight ((Z (C.left e q)).v a) ((Z (C.right e q)).v a)
          ((Y e q).v a) ((Y (C.left e q) q).v a) ((Y (C.right e q) q).v a))/h := by
  simp only [Catalog.degreeGateParameterLogForce,DegreeGateParameterJet.affineSum,
    DegreeGateParameterJet.neg,DegreeGateParameterJet.mul,DegreeGateParameterJet.exp,
    DegreeGateParameterJet.logOneSub,degree_gate_parameter_body_value C τ Z Y a h ha e _ (fun _=>hY _ _)]
  rw [Finset.sum_neg_distrib,sub_eq_add_neg,Finset.sum_div]
  congr 2
  apply Finset.sum_congr rfl
  intro q _
  rw [Real.exp_neg,Real.exp_log (sub_pos.mpr (hY _ _))]
  unfold cavityFaceWeight cavityChildWeight
  simp only [Real.exp_add,div_eq_mul_inv,mul_inv_rev]
  ring

end
end JSP960.BookPrivateCavity
