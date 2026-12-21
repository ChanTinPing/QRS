module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterTimeVector
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Filter MeasureTheory JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Topology
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

theorem degree_gate_clamped_log_vector_time (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S a : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h) (k : Fin 4)
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (ha : a∈Icc (0:ℝ) 1) (s : ℝ) (hs : s∈Ioo 0 S) :
    HasDerivAt (C.degreeGateClampedLogVector M h S a k)
      (C.degreeGateClampedLogRhs M τ h S a k s) s := by
  apply hasDerivAt_pi.mpr
  intro e
  exact degree_gate_parameter_integral_deriv_time _ _ S s
    (DegreeGateParameterJet.joint_vec_section _
      (degree_gate_clamped_log_field_joint C τ M hM h S hh hS hCut e) a k)
    (fun t ht=>degree_gate_clamped_log_field_integral C τ M hM h S hh hS hCut H a t ha ht e k) hs

theorem degree_gate_clamped_hit_vector_time (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S a : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h) (k : Fin 4)
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (ha : a∈Icc (0:ℝ) 1) (s : ℝ) (hs : s∈Ioo 0 S) :
    HasDerivAt (C.degreeGateClampedHitVector M h S a k)
      (C.degreeGateClampedHitRhs M τ h S a k s) s := by
  apply hasDerivAt_pi.mpr
  intro i
  exact degree_gate_parameter_integral_deriv_time _ _ S s
    (DegreeGateParameterJet.joint_vec_section _
      (degree_gate_clamped_hit_field_joint C τ M hM h S hh hS hCut i.1.1 i.1.2) a k)
    (fun t ht=>degree_gate_clamped_hit_field_integral C τ M hM h S hh hS hCut H a t ha ht i.1.1 i.1.2 i.2 k) hs

theorem degree_gate_clamped_log_vector_zero (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S a : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h) (k : Fin 4)
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (ha : a∈Icc (0:ℝ) 1) :
    C.degreeGateClampedLogVector M h S a k 0=0 := by
  funext e
  exact (degree_gate_clamped_log_field_integral C τ M hM h S hh hS hCut H a 0 ha ⟨le_rfl,hS⟩ e k).trans
    intervalIntegral.integral_same

theorem degree_gate_clamped_hit_vector_zero (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S a : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h) (k : Fin 4)
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (ha : a∈Icc (0:ℝ) 1) :
    C.degreeGateClampedHitVector M h S a k 0=0 := by
  funext i
  exact (degree_gate_clamped_hit_field_integral C τ M hM h S hh hS hCut H a 0 ha ⟨le_rfl,hS⟩ i.1.1 i.1.2 i.2 k).trans
    intervalIntegral.integral_same

end
end JSP960.BookPrivateCavity
