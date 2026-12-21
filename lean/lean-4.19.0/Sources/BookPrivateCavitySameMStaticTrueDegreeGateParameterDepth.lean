module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterJoint
public import BookPrivateCavitySameMStaticTrueDegreeGatePicardLimit
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal Classical BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T]

theorem degree_gate_weighted_jet_joint (C : Catalog (E:=E) (T:=T))
    (τ : T) (J : E→T→ℝ→DegreeGateParameterJet) (e : E) (q : T)
    (hJ : ∀ e q,DegreeGateParameterJet.JointContinuous (J e q)) :
    DegreeGateParameterJet.JointContinuous (fun t=>C.degreeGateParameterWeighted τ (fun e q=>J e q t) e q) := by
  apply DegreeGateParameterJet.mul_joint
  · apply DegreeGateParameterJet.mul_joint <;> apply DegreeGateParameterJet.const_joint <;>
      exact ⟨by unfold DegreeGateParameterJet.affine; fun_prop,continuous_const,continuous_const,continuous_const⟩
  · apply DegreeGateParameterJet.mul_joint <;>
      apply DegreeGateParameterJet.prod_joint <;>
      exact fun z _=>DegreeGateParameterJet.oneSub_joint _ (hJ _ z)

def Catalog.degreeGateParameterDepth (C : Catalog (E:=E) (T:=T)) (τ : T) :
    ℕ→E→T→ℝ→DegreeGateParameterJet
  | 0,_,_,t=>DegreeGateParameterJet.const t
  | n+1,e,q,t=>DegreeGateParameterJet.integral
      (fun u=>C.degreeGateParameterWeighted τ (fun g o=>C.degreeGateParameterDepth τ n g o u) e q) t

theorem degree_gate_parameter_depth_joint (C : Catalog (E:=E) (T:=T)) (τ : T)
    (n : ℕ) : ∀ e q,DegreeGateParameterJet.JointContinuous (C.degreeGateParameterDepth τ n e q) := by
  induction n with
  | zero =>
    intro e q
    exact ⟨continuous_snd,continuous_const,continuous_const,continuous_const⟩
  | succ n ih =>
    intro e q
    exact DegreeGateParameterJet.integral_joint _ (degree_gate_weighted_jet_joint C τ _ e q ih)

theorem degree_gate_parameter_depth_wellFormed (C : Catalog (E:=E) (T:=T)) (τ : T)
    (n : ℕ) :
    ∀ e q t,0≤t→(C.degreeGateParameterDepth τ n e q t).WellFormed (Ioo (0:ℝ) 1) := by
  induction n with
  | zero => exact fun _ _ t _=>DegreeGateParameterJet.const_wellFormed t _
  | succ n ih =>
    intro e q t ht
    apply DegreeGateParameterJet.integral_wellFormed_unit _ t ht
      (degree_gate_weighted_jet_joint C τ _ e q (degree_gate_parameter_depth_joint C τ n))
    exact fun u hu=>degree_gate_weighted_jet_wellFormed C τ _ e q _
      (fun g o=>ih g o u hu.1.le)

theorem degree_gate_parameter_depth_value (C : Catalog (E:=E) (T:=T)) (τ : T)
    (n : ℕ) (a : ℝ) (ha : a∈Icc (0:ℝ) 1) :
    ∀ e q t,t∈Icc (0:ℝ) 1→
      (C.degreeGateParameterDepth τ n e q t).v a=C.degGateDepth τ (.ofReal a) n e q t := by
  have hA : ENNReal.ofReal a≤1 := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ha.2
  letI : Fact (ENNReal.ofReal a≤1) := ⟨hA⟩
  induction n with
  | zero =>
    intro e q t ht
    change t=_
    rw [Catalog.degGateDepth,degree_gate_regular_hit_toReal_integral C _ 0 e q _
      (fun g=>degree_gate_regular_mass_continuous C τ (.ofReal a) 0 g (some q))]
    simp [Catalog.gatedMass,Catalog.gatedSurvives,clipTime,ht.1,ht.2]
  | succ n ih =>
    intro e q t ht
    rw [degree_gate_depth_step C τ (.ofReal a) n e q t ht]
    change (∫ u in (0:ℝ)..t,(C.degreeGateParameterWeighted τ
      (fun g o=>C.degreeGateParameterDepth τ n g o u) e q).v a)=_
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u∈Icc (0:ℝ) 1 := (by
      simpa only [uIcc_of_le ht.1] using hu : u∈Icc (0:ℝ) t) |> fun h=>⟨h.1,h.2.trans ht.2⟩
    dsimp only
    rw [degree_gate_weighted_jet_value C τ _ e q a u ha]
    unfold Catalog.degreeGateWeighted Catalog.omit
    simp only [ih _ _ _ hu']

end
end JSP960.BookPrivateCavity
