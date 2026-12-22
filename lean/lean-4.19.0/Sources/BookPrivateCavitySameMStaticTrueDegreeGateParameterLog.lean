module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterJoint
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedTaylorLog
public import BookPrivateCavitySameMStaticTrueDegreeGateRegODE
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset
open scoped Classical BigOperators
noncomputable section

def DegreeGateParameterJet.logOneSub (F : DegreeGateParameterJet) : DegreeGateParameterJet :=
  ⟨fun a=> Real.log (1-F.v a),fun a=>-degreeGateLogDenomD F.v F.d a,
    fun a=>-degreeGateLogDenomDD F.v F.d F.dd a,
    fun a=>-degreeGateLogDenomDDD F.v F.d F.dd F.ddd a⟩

theorem DegreeGateParameterJet.logOneSub_wellFormed (F : DegreeGateParameterJet) (U : Set ℝ)
    (hF : F.WellFormed U) (hP : ∀ a∈U,F.v a<1) : F.logOneSub.WellFormed U := by
  intro a ha
  obtain ⟨h₀,h₁,h₂⟩ := hF a ha
  have hN : 1-F.v a≠0 := sub_ne_zero.mpr (hP a ha).ne'
  have hA := (degree_gate_logdenom_first F.v F.d a h₀ hN).neg
  have hB := (degree_gate_logdenom_second F.v F.d F.dd a h₀ h₁ hN).neg
  have hC := (degree_gate_logdenom_third F.v F.d F.dd F.ddd a h₀ h₁ h₂ hN).neg
  refine ⟨?_,hB,hC⟩
  convert hA using 1
  · funext b
    simp [logOneSub,degreeGateLogDenom]
  · rfl

def DegreeGateParameterJet.affineSum {T : Type*} (c : ℝ) (A : Finset T)
    (F : T→DegreeGateParameterJet) : DegreeGateParameterJet :=
  ⟨fun a=>c+∑ q∈A,(F q).v a,fun a=>∑ q∈A,(F q).d a,
    fun a=>∑ q∈A,(F q).dd a,fun a=>∑ q∈A,(F q).ddd a⟩

theorem DegreeGateParameterJet.affineSum_wellFormed {T : Type*} (c : ℝ) (A : Finset T)
    (F : T→DegreeGateParameterJet) (U : Set ℝ) (hF : ∀ q∈A,(F q).WellFormed U) :
    (affineSum c A F).WellFormed U := by
  intro a ha
  exact ⟨(HasDerivAt.fun_sum (fun q hq=>(hF q hq a ha).1)).const_add c,
    HasDerivAt.fun_sum (fun q hq=>(hF q hq a ha).2.1),
    HasDerivAt.fun_sum (fun q hq=>(hF q hq a ha).2.2)⟩

theorem degree_gate_parameter_log_normalized (A : Finset T) (F : T→DegreeGateParameterJet)
    (s a : ℝ) (hF : ∀ q∈A,(F q).v a<1) :
    (DegreeGateParameterJet.affineSum s A (fun q=>(F q).logOneSub)).v a =
      degreeGateRegularLog A (fun q _=>(F q).v a) s := by
  unfold DegreeGateParameterJet.affineSum degreeGateRegularLog degreeGateRegularProduct
  simp only [DegreeGateParameterJet.logOneSub]
  rw [Real.log_prod]
  exact fun q hq=>sub_ne_zero.mpr (hF q hq).ne'

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
