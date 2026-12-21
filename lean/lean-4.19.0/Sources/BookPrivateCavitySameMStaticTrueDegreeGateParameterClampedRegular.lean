module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterClamped
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterForceRegularity
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset Filter JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal Classical Topology
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

theorem degree_gate_parameter_clamped_wellFormed (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h) :
    (∀ s e q,(degreeGateParameterClampedHit M h S s e q).WellFormed (Ioo (0:ℝ) 1)) ∧
    (∀ s e,(C.degreeGateParameterClampedLog M h S s e).WellFormed (Ioo (0:ℝ) 1)) := by
  have hu (s : ℝ) : degreeGateWindowClamp S s∈Icc (0:ℝ) S :=
    ⟨le_min hS (le_max_left _ _),min_le_left _ _⟩
  have ht (s : ℝ) := degree_gate_normal_time_in_closed_early h S _ hh hCut (hu s)
  exact ⟨fun s e q=>degree_gate_parameter_limit_wellFormed C τ M hM e q _ ⟨(ht s).1,(ht s).2.le⟩,
    fun s e=>degree_gate_parameter_normal_log_wellFormed C τ M hM h _ (ht s) e⟩

theorem degree_gate_parameter_native_clamped_hit (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (a : ℝ) (ha : a∈Icc (0:ℝ) 1) [Fact (ENNReal.ofReal a≤1)]
    (K : C(ClockWindow,(E×T)→ℝ)) (hK : Tendsto (C.degreeGateDepthMap τ (.ofReal a)) atTop (𝓝 K))
    (h S : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h) :
    ∀ s e q,(degreeGateParameterClampedHit M h S s e q).v a =
      degreeGateNormalHit K h e q (degreeGateWindowClamp S s) := by
  intro s e q
  have hu : degreeGateWindowClamp S s∈Icc (0:ℝ) S :=
    ⟨le_min hS (le_max_left _ _),min_le_left _ _⟩
  have ht := degree_gate_normal_time_in_closed_early h S _ hh hCut hu
  exact degree_gate_parameter_normal_hit_value C τ M hM a ha K hK e q h _ ⟨ht.1,ht.2.le⟩

theorem degree_gate_parameter_native_clamped_log (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (a : ℝ) (ha : a∈Icc (0:ℝ) 1) [Fact (ENNReal.ofReal a≤1)]
    (K : C(ClockWindow,(E×T)→ℝ)) (hK : Tendsto (C.degreeGateDepthMap τ (.ofReal a)) atTop (𝓝 K))
    (h S : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h) :
    ∀ s e,(C.degreeGateParameterClampedLog M h S s e).v a =
      C.degreeGateNormalLog K h e (degreeGateWindowClamp S s) := by
  intro s e
  have hu : degreeGateWindowClamp S s∈Icc (0:ℝ) S :=
    ⟨le_min hS (le_max_left _ _),min_le_left _ _⟩
  exact degree_gate_parameter_normal_log_value C τ M hM a ha K hK e h _
    (degree_gate_normal_time_in_closed_early h S _ hh hCut hu)

end
end JSP960.BookPrivateCavity
