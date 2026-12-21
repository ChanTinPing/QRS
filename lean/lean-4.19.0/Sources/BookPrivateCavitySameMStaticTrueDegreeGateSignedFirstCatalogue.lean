module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstResidual
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T]

theorem degree_gate_jet_denom_first_bound (F : DegreeGateParameterJet) (a Y : ℝ)
    (hY : 0≤Y) (hD : |F.d a|≤Y) (h0 : F.v a≤1/2) :
    |degreeGateLogDenomD F.v F.d a|≤2*Y := by
  have hp : 0<1-F.v a := by linarith
  unfold degreeGateLogDenomD
  rw [abs_div,abs_of_nonneg hp.le,div_le_iff₀ hp]
  exact hD.trans (by nlinarith only [mul_nonneg hY (show 0≤1-2*F.v a by linarith)])

theorem degree_gate_signed_catalog_first_resource (C : Catalog (E:=E) (T:=T)) (τ : T)
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet) (k : T→ℝ)
    (a h M N B D K : ℝ) (ha : 0≤a) (hh : 0<h)
    (hM : 0≤M) (hN : 0≤N) (hB : 0≤B) (e : E)
    (hW : ∀ q∈C.offers e,C.degreeGateParameterWeight τ e q=DegreeGateParameterJet.affine 1 (-k q))
    (hk : ∀ q∈C.offers e,0≤k q ∧ a*k q≤1)
    (hK : ∑ q∈C.offers e,k q≤K)
    (hBase : ∀ q∈C.offers e,
      |Real.exp ((C.degreeGateParameterFaceExponent Z Y e q).v a)|≤B ∧
      |Real.exp ((C.degreeGateParameterFaceExponent Z Y e q).v a)-1|≤D)
    (hZ : ∀ e,|(Z e).d a|≤M)
    (hY : ∀ q∈C.offers e, ((|(Y (C.left e q) q).d a|≤N ∧ (Y (C.left e q) q).v a≤1/2) ∧
      (|(Y (C.right e q) q).d a|≤N ∧ (Y (C.right e q) q).v a≤1/2) ∧
      (|(Y e q).d a|≤N ∧ (Y e q).v a≤1/2))) :
    |(C.degreeGateParameterLogForce τ Z Y h e).d a+
      ((∑ q∈C.offers e,((Z (C.left e q)).d a+(Z (C.right e q)).d a))/h)| ≤
      ((2*M)*(((C.offers e).card:ℝ)*D+a*K)+6*N*B*((C.offers e).card:ℝ)+B*K)/h := by
  let b := fun q=>Real.exp ((C.degreeGateParameterFaceExponent Z Y e q).v a)
  let l := fun q=>(Z (C.left e q)).d a
  let r := fun q=>(Z (C.right e q)).d a
  let p := fun e q=>degreeGateLogDenomD (Y e q).v (Y e q).d a
  have hp (e : E) (q : T) (h : |(Y e q).d a|≤N ∧ (Y e q).v a≤1/2) : |p e q|≤2*N :=
    degree_gate_jet_denom_first_bound (Y e q) a N hN h.1 h.2
  have hf := degree_gate_signed_first_row (C.offers e) k b l r (fun q=>p (C.left e q) q)
    (fun q=>p (C.right e q) q) (fun q=>p e q) a h M (2*N) B D K ha hh hM (by positivity)
    hB hk hBase hK (fun q _=>hZ _) (fun q _=>hZ _) (fun q hq=>hp _ q (hY q hq).1)
      (fun q hq=>hp _ q (hY q hq).2.1) (fun q hq=>hp _ q (hY q hq).2.2)
  have hRow : (C.degreeGateParameterLogForce τ Z Y h e).d a =
      -(∑ q∈C.offers e,b q*((1-a*k q)*(l q+r q+p (C.left e q) q+p (C.right e q) q+p e q)-k q))/h := by
    change (∑ q∈C.offers e,-(((C.degreeGateParameterBody τ Z Y h e q).mul
        (Y e q).logOneSub.neg.exp).d a))=_
    rw [Finset.sum_neg_distrib,neg_div,Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    rw [degree_gate_parameter_face_form C τ,hW q hq]
    change ((DegreeGateParameterJet.const h⁻¹).mul
      (degreeGateParameterAffineExp (k q) (C.degreeGateParameterFaceExponent Z Y e q))).d a = _
    simp only [DegreeGateParameterJet.mul,DegreeGateParameterJet.const,zero_mul,zero_add,
      degree_gate_parameter_affineExp_first]
    dsimp only [b,l,r,p,Catalog.degreeGateParameterFaceExponent,Catalog.degreeGateParameterBranchExponent,
      DegreeGateParameterJet.add,DegreeGateParameterJet.neg,DegreeGateParameterJet.logOneSub]
    ring
  rw [hRow,←add_div]
  convert hf using 1
  · congr 2
    ring
  · ring

end
end JSP960.BookPrivateCavity
