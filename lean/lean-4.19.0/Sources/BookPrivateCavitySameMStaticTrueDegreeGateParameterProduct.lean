module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterJet
public import BookPrivateCavitySameMStaticTrueDegreeGatePicardDepth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset
open scoped Classical BigOperators
noncomputable section

def DegreeGateParameterJet.prod {T : Type*} (F : T→DegreeGateParameterJet) :
    List T→DegreeGateParameterJet
  | []=>const 1
  | q::qs=>(F q).mul (prod F qs)

theorem DegreeGateParameterJet.prod_wellFormed {T : Type*} (F : T→DegreeGateParameterJet)
    (L : List T) (U : Set ℝ) (hF : ∀ q∈L,(F q).WellFormed U) : (prod F L).WellFormed U := by
  induction L with
  | nil => exact const_wellFormed 1 U
  | cons q qs ih =>
    exact mul_wellFormed _ _ U (hF q (by simp))
      (ih (fun p hp=>hF p (by simp [hp])))

theorem DegreeGateParameterJet.prod_value {T : Type*} (F : T→DegreeGateParameterJet)
    (L : List T) (a : ℝ) : (prod F L).v a=(L.map fun q=>(F q).v a).prod := by
  induction L with
  | nil => rfl
  | cons q qs ih => simp [prod,mul,ih]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

namespace JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset
open scoped ENNReal Classical BigOperators
noncomputable section

variable {E T : Type} [DecidableEq T]

def Catalog.degreeGateParameterOmit (C : Catalog (E:=E) (T:=T))
    (J : E→T→DegreeGateParameterJet) (e : E) (q : T) : DegreeGateParameterJet :=
  DegreeGateParameterJet.prod (fun z=>(J e z).oneSub) ((C.offers e).erase q).toList

theorem degree_gate_omit_jet_wellFormed (C : Catalog (E:=E) (T:=T))
    (J : E→T→DegreeGateParameterJet) (e : E) (q : T) (U : Set ℝ)
    (hJ : ∀ e q,(J e q).WellFormed U) : (C.degreeGateParameterOmit J e q).WellFormed U :=
  DegreeGateParameterJet.prod_wellFormed _ _ _
    (fun z _=>DegreeGateParameterJet.oneSub_wellFormed _ _ (hJ e z))


def Catalog.degreeGateParameterWeight (C : Catalog (E:=E) (T:=T))
    (τ : T) (e : E) (q : T) : DegreeGateParameterJet :=
  let w (g : E) := DegreeGateParameterJet.affine 1 (if τ∈C.privateOffers g (some q) then -1 else 0)
  (w (C.left e q)).mul (w (C.right e q))

def Catalog.degreeGateParameterWeighted (C : Catalog (E:=E) (T:=T))
    (τ : T) (J : E→T→DegreeGateParameterJet) (e : E) (q : T) : DegreeGateParameterJet :=
  (C.degreeGateParameterWeight τ e q).mul
    ((C.degreeGateParameterOmit J (C.left e q) q).mul (C.degreeGateParameterOmit J (C.right e q) q))

theorem degree_gate_weighted_jet_wellFormed (C : Catalog (E:=E) (T:=T))
    (τ : T) (J : E→T→DegreeGateParameterJet) (e : E) (q : T) (U : Set ℝ)
    (hJ : ∀ e q,(J e q).WellFormed U) :
    (C.degreeGateParameterWeighted τ J e q).WellFormed U := by
  apply DegreeGateParameterJet.mul_wellFormed
  · apply DegreeGateParameterJet.mul_wellFormed <;> exact DegreeGateParameterJet.affine_wellFormed _ _ _
  · exact DegreeGateParameterJet.mul_wellFormed _ _ _ (degree_gate_omit_jet_wellFormed _ _ _ _ _ hJ)
      (degree_gate_omit_jet_wellFormed _ _ _ _ _ hJ)

theorem degree_gate_omit_jet_val (C : Catalog (E:=E) (T:=T))
    (J : E→T→DegreeGateParameterJet) (e : E) (q : T) (a t : ℝ) :
    (C.degreeGateParameterOmit J e q).v a =
      C.omit (fun e q _=> (J e q).v a) e q t := by
  rw [Catalog.degreeGateParameterOmit,DegreeGateParameterJet.prod_value]
  simp [Catalog.omit,DegreeGateParameterJet.oneSub,Finset.prod_toList]

theorem degree_gate_weighted_jet_value (C : Catalog (E:=E) (T:=T))
    (τ : T) (J : E→T→DegreeGateParameterJet) (e : E) (q : T) (a t : ℝ)
    (ha : a∈Set.Icc (0:ℝ) 1) :
    (C.degreeGateParameterWeighted τ J e q).v a =
      C.degreeGateWeighted τ (ENNReal.ofReal a) (fun e q _=> (J e q).v a) e q t := by
  have hA : ENNReal.ofReal a≤1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ha.2
  have hR : (1-ENNReal.ofReal a).toReal=1-a := by
    rw [ENNReal.toReal_sub_of_le hA ENNReal.one_ne_top,ENNReal.toReal_one,ENNReal.toReal_ofReal ha.1]
  simp only [Catalog.degreeGateParameterWeighted,DegreeGateParameterJet.mul,degree_gate_omit_jet_val,
    Catalog.degreeGateWeighted,Catalog.degreeGateParameterWeight,Catalog.degreeGateChildWeight,
    DegreeGateParameterJet.affine]
  rw [hR, degree_gate_omit_jet_val C J (C.left e q) q a t,
    degree_gate_omit_jet_val C J (C.right e q) q a t]
  split_ifs <;> ring

end
end JSP960.BookPrivateCavity
