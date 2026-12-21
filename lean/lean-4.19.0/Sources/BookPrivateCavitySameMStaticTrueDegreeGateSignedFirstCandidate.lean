module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstCatalogue
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T]

theorem degree_gate_signed_catalog_first_hit (C : Catalog (E:=E) (T:=T)) (τ : T)
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet)
    (a h M N B k : ℝ) (ha : 0≤a) (hh : 0<h) (hN : 0≤N) (hB : 0≤B) (e : E) (q : T)
    (hW : C.degreeGateParameterWeight τ e q=DegreeGateParameterJet.affine 1 (-k))
    (hk : 0≤k) (hk' : a*k≤1)
    (hBase : |Real.exp ((C.degreeGateParameterBranchExponent Z Y e q).v a)|≤B)
    (hZ : ∀ e,|(Z e).d a|≤M)
    (hYL : |(Y (C.left e q) q).d a|≤N ∧ (Y (C.left e q) q).v a≤1/2)
    (hYR : |(Y (C.right e q) q).d a|≤N ∧ (Y (C.right e q) q).v a≤1/2) :
    |(C.degreeGateParameterBody τ Z Y h e q).d a|≤B*(2*M+4*N+k)/h := by
  let p := fun e=>degreeGateLogDenomD (Y e q).v (Y e q).d a
  have hp (e : E) (h : |(Y e q).d a|≤N ∧ (Y e q).v a≤1/2) : |p e|≤2*N :=
    degree_gate_jet_denom_first_bound (Y e q) a N hN h.1 h.2
  have hf := degree_gate_signed_first_incidence k (Real.exp ((C.degreeGateParameterBranchExponent Z Y e q).v a))
    ((Z (C.left e q)).d a) ((Z (C.right e q)).d a) (p (C.left e q)) (p (C.right e q))
    a h M (2*N) B ha hh hB hk hk' hBase (hZ _) (hZ _) (hp _ hYL) (hp _ hYR)
  have hBody : C.degreeGateParameterBody τ Z Y h e q =
      (DegreeGateParameterJet.const h⁻¹).mul
        (degreeGateParameterAffineExp k (C.degreeGateParameterBranchExponent Z Y e q)) := by
    unfold Catalog.degreeGateParameterBody degreeGateParameterAffineExp Catalog.degreeGateParameterBranchExponent
    rw [hW]
  rw [hBody]
  simp only [DegreeGateParameterJet.const,DegreeGateParameterJet.mul,zero_mul,zero_add,
    degree_gate_parameter_affineExp_first]
  convert hf using 1
  · congr 1
    dsimp only [p,Catalog.degreeGateParameterBranchExponent,DegreeGateParameterJet.add,
      DegreeGateParameterJet.neg,DegreeGateParameterJet.logOneSub]
    ring
  · ring

end
end JSP960.BookPrivateCavity
