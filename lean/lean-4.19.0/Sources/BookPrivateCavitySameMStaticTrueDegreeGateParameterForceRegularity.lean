module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterForce
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal Classical BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T]

theorem degree_gate_parameter_body_wellFormed (C : Catalog (E:=E) (T:=T)) (τ : T)
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet)
    (h : ℝ) (e : E) (q : T) (U : Set ℝ)
    (hZ : ∀ e,(Z e).WellFormed U) (hY : ∀ e,(Y e q).WellFormed U) (hP : ∀ e,∀ a∈U,(Y e q).v a<1) :
    (C.degreeGateParameterBody τ Z Y h e q).WellFormed U := by
  apply DegreeGateParameterJet.mul_wellFormed _ _ _ (DegreeGateParameterJet.const_wellFormed _ _)
  apply DegreeGateParameterJet.mul_wellFormed
  · apply DegreeGateParameterJet.mul_wellFormed <;> exact DegreeGateParameterJet.affine_wellFormed _ _ _
  · apply DegreeGateParameterJet.exp_wellFormed
    apply DegreeGateParameterJet.add_wellFormed
    · exact DegreeGateParameterJet.add_wellFormed _ _ _ (hZ _) (hZ _)
    · apply DegreeGateParameterJet.neg_wellFormed
      apply DegreeGateParameterJet.add_wellFormed <;>
        exact DegreeGateParameterJet.logOneSub_wellFormed _ _ (hY _) (hP _)

theorem degree_gate_parameter_body_joint (C : Catalog (E:=E) (T:=T)) (τ : T)
    (Z : ℝ→E→DegreeGateParameterJet) (Y : ℝ→E→T→DegreeGateParameterJet)
    (h : ℝ) (e : E) (q : T)
    (hZ : ∀ e,DegreeGateParameterJet.JointContinuous (fun s=>Z s e))
    (hY : ∀ e,DegreeGateParameterJet.JointContinuous (fun s=>Y s e q))
    (hP : ∀ e a s,(Y s e q).v a≠1) :
    DegreeGateParameterJet.JointContinuous (fun s=>C.degreeGateParameterBody τ (Z s) (Y s) h e q) := by
  apply DegreeGateParameterJet.mul_joint
  · exact DegreeGateParameterJet.const_joint _ ⟨continuous_const,continuous_const,continuous_const,continuous_const⟩
  · apply DegreeGateParameterJet.mul_joint
    · apply DegreeGateParameterJet.mul_joint <;> apply DegreeGateParameterJet.const_joint <;>
        exact ⟨by unfold DegreeGateParameterJet.affine; fun_prop,continuous_const,continuous_const,continuous_const⟩
    · apply DegreeGateParameterJet.exp_joint
      apply DegreeGateParameterJet.add_joint
      · exact DegreeGateParameterJet.add_joint _ _ (hZ _) (hZ _)
      · apply DegreeGateParameterJet.neg_joint
        apply DegreeGateParameterJet.add_joint <;>
          exact DegreeGateParameterJet.logOneSub_joint _ (hY _) (hP _)

theorem degree_gate_parameter_logForce_wellFormed (C : Catalog (E:=E) (T:=T)) (τ : T)
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet)
    (h : ℝ) (e : E) (U : Set ℝ)
    (hZ : ∀ e,(Z e).WellFormed U) (hY : ∀ e q,(Y e q).WellFormed U)
    (hP : ∀ e q,∀ a∈U,(Y e q).v a<1) :
    (C.degreeGateParameterLogForce τ Z Y h e).WellFormed U := by
  apply DegreeGateParameterJet.affineSum_wellFormed
  intro q _
  apply DegreeGateParameterJet.neg_wellFormed
  apply DegreeGateParameterJet.mul_wellFormed
  · exact degree_gate_parameter_body_wellFormed C τ Z Y h e q _ hZ (fun g=>hY g q) (fun g=>hP g q)
  · apply DegreeGateParameterJet.exp_wellFormed
    apply DegreeGateParameterJet.neg_wellFormed
    exact DegreeGateParameterJet.logOneSub_wellFormed _ _ (hY e q) (hP e q)

theorem degree_gate_parameter_logForce_joint (C : Catalog (E:=E) (T:=T)) (τ : T)
    (Z : ℝ→E→DegreeGateParameterJet) (Y : ℝ→E→T→DegreeGateParameterJet)
    (h : ℝ) (e : E)
    (hZ : ∀ e,DegreeGateParameterJet.JointContinuous (fun s=>Z s e))
    (hY : ∀ e q,DegreeGateParameterJet.JointContinuous (fun s=>Y s e q))
    (hP : ∀ e q a s,(Y s e q).v a≠1) :
    DegreeGateParameterJet.JointContinuous (fun s=>C.degreeGateParameterLogForce τ (Z s) (Y s) h e) := by
  apply DegreeGateParameterJet.affineSum_joint _ _ _ continuous_const
  intro q _
  apply DegreeGateParameterJet.neg_joint
  apply DegreeGateParameterJet.mul_joint
  · exact degree_gate_parameter_body_joint C τ Z Y h e q hZ (fun g=>hY g q) (fun g=>hP g q)
  · apply DegreeGateParameterJet.exp_joint
    apply DegreeGateParameterJet.neg_joint
    exact DegreeGateParameterJet.logOneSub_joint _ (hY e q) (hP e q)

end
end JSP960.BookPrivateCavity
