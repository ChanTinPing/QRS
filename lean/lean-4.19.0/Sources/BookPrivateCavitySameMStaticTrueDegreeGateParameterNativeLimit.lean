module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterJetLimit
public import BookPrivateCavitySameMStaticTrueDegreeGateInitialAtZero
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Filter JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal Topology
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

theorem degree_gate_parameter_limit_value (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (a : ℝ) (ha : a∈Icc (0:ℝ) 1) [Fact (ENNReal.ofReal a≤1)]
    (K : C(ClockWindow,(E×T)→ℝ)) (hK : Tendsto (C.degreeGateDepthMap τ (.ofReal a)) atTop (𝓝 K))
    (e : E) (q : T) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    (degreeGateParameterLimitAt M e q t).v a=extendMap K e q t := by
  have haM := (degree_gate_parameter_uniform_component C τ M hM e q t ht (0:Fin 4)).tendsto_at ha
  have htK := degree_gate_depth_pointwise C τ (.ofReal a) K hK e q (⟨t,ht⟩ : ClockWindow)
  have hc : (fun n=>(C.degreeGateParameterDepth τ n e q t).vec a (0:Fin 4)) =
      (fun n=>C.degGateDepth τ (.ofReal a) n e q t) := by
    funext n
    exact degree_gate_parameter_depth_value C τ n a ha e q t ht
  rw [hc] at haM
  exact tendsto_nhds_unique haM htK

theorem degree_gate_parameter_normal_hit_value (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (a : ℝ) (ha : a∈Icc (0:ℝ) 1) [Fact (ENNReal.ofReal a≤1)]
    (K : C(ClockWindow,(E×T)→ℝ)) (hK : Tendsto (C.degreeGateDepthMap τ (.ofReal a)) atTop (𝓝 K))
    (e : E) (q : T) (h s : ℝ) (ht : degreeGateTime h s∈Icc (0:ℝ) 1) :
    (degreeGateParameterLimitAt M e q (degreeGateTime h s)).v a=degreeGateNormalHit K h e q s :=
  degree_gate_parameter_limit_value C τ M hM a ha K hK e q _ ht

end
end JSP960.BookPrivateCavity
