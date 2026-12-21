module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterVectorField
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterFactorial
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

def Catalog.degreeGateParameterVectorDepth (C : Catalog (E:=E) (T:=T)) (τ : T)
    (n : ℕ) (a t : ℝ) : DegreeGateJetState E T :=
  fun j=>(C.degreeGateParameterDepth τ n j.1 j.2 t).vec a

omit [Fintype E] [Fintype T] in
theorem degree_gate_parameter_vector_joint (C : Catalog (E:=E) (T:=T)) (τ : T)
    (n : ℕ) : Continuous (fun x : ℝ×ℝ=>C.degreeGateParameterVectorDepth τ n x.1 x.2) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro k
  obtain ⟨h₀,h₁,h₂,h₃⟩ := degree_gate_parameter_depth_joint C τ n j.1 j.2
  fin_cases k
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem degree_gate_parameter_field_at_depth_continuous (C : Catalog (E:=E) (T:=T)) (τ : T)
    (n : ℕ) (a : ℝ) :
    Continuous (fun u=>C.degreeGateParameterField τ (a,C.degreeGateParameterVectorDepth τ n a u)) := by
  have h₀ : Continuous (fun u : ℝ=>(a,u)) := continuous_const.prodMk continuous_id
  have h := (degree_gate_parameter_vector_joint C τ n).comp h₀
  exact (degree_gate_parameter_field_contDiff C τ).continuous.comp (continuous_const.prodMk h)

theorem degree_gate_parameter_vector_successor (C : Catalog (E:=E) (T:=T)) (τ : T)
    (n : ℕ) (a t : ℝ) :
    C.degreeGateParameterVectorDepth τ (n+1) a t =
      ∫ u in (0:ℝ)..t,C.degreeGateParameterField τ (a,C.degreeGateParameterVectorDepth τ n a u) := by
  let F := fun u=>C.degreeGateParameterField τ (a,C.degreeGateParameterVectorDepth τ n a u)
  have hF : Continuous F := degree_gate_parameter_field_at_depth_continuous C τ n a
  funext j k
  let L₁ : DegreeGateJetState E T →L[ℝ] (Fin 4→ℝ) := ContinuousLinearMap.proj j
  let L₂ : (Fin 4→ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  let L : DegreeGateJetState E T →L[ℝ] ℝ := L₂.comp L₁
  change C.degreeGateParameterVectorDepth τ (n+1) a t j k=L (∫ u in (0:ℝ)..t,F u)
  rw [←L.intervalIntegral_comp_comm (hF.intervalIntegrable _ _)]
  let H := fun u=>C.degreeGateParameterWeighted τ (fun e q=>C.degreeGateParameterDepth τ n e q u) j.1 j.2
  have hL (u : ℝ) : L (F u)=(H u).vec a k :=
    congrFun (degree_gate_parameter_weighted_freeze C τ
      (fun e q=>C.degreeGateParameterDepth τ n e q u) j.1 j.2 a) k
  simp_rw [hL]
  fin_cases k <;> rfl

end
end JSP960.BookPrivateCavity
