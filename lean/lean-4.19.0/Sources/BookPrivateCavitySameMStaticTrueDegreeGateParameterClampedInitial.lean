module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterClampedRegular
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterVectorCompare
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset Filter JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal Classical BigOperators Topology
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

theorem degree_gate_parameter_clamped_initial (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (a : ℝ) (ha : a∈Icc (0:ℝ) 1) (h S : ℝ) (hS : 0≤S) :
    (∀ e q,(degreeGateParameterClampedHit M h S 0 e q).v a=0) ∧
    (∀ e,(C.degreeGateParameterClampedLog M h S 0 e).v a=0) := by
  have hC := degree_gate_windowClamp_eq (show (0:ℝ)∈Icc 0 S from ⟨le_rfl,hS⟩)
  have hI := degree_gate_parameter_vector_limit_step C τ M hM a 0 ha (by norm_num)
  rw [intervalIntegral.integral_same] at hI
  have hY (e : E) (q : T) : (degreeGateParameterClampedHit M h S 0 e q).v a=0 := by
    unfold degreeGateParameterClampedHit degreeGateParameterLimitAt
    rw [hC,degree_gate_normal_time_zero]
    exact congrArg (fun X : DegreeGateJetState E T=>X (e,q) 0) hI
  refine ⟨hY,fun e=>?_⟩
  change degreeGateWindowClamp S 0+
    (∑ q∈C.offers e,Real.log (1-(degreeGateParameterClampedHit M h S 0 e q).v a))=0
  simp [hC,hY]

end
end JSP960.BookPrivateCavity
