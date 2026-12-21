module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterClampedRegular
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Filter Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical Topology
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

theorem degree_gate_parameter_zero_type_independent (C : Catalog (E:=E) (T:=T)) (τ σ : T)
    (M L : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (hL : Tendsto (C.degreeGateParameterContinuousDepth σ) atTop (𝓝 L))
    (e : E) (q : T) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    (degreeGateParameterLimitAt M e q t).v 0=(degreeGateParameterLimitAt L e q t).v 0 := by
  have hA : (0:ℝ)∈Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hS := (degree_gate_parameter_uniform_component C τ M hM e q t ht (0:Fin 4)).tendsto_at hA
  have hT := (degree_gate_parameter_uniform_component C σ L hL e q t ht (0:Fin 4)).tendsto_at hA
  change Tendsto (fun n=>(C.degreeGateParameterDepth τ n e q t).v 0) atTop
    (𝓝 ((degreeGateParameterLimitAt M e q t).v 0)) at hS
  change Tendsto (fun n=>(C.degreeGateParameterDepth σ n e q t).v 0) atTop
    (𝓝 ((degreeGateParameterLimitAt L e q t).v 0)) at hT
  have hEqual (n : ℕ) : (C.degreeGateParameterDepth τ n e q t).v 0=(C.degreeGateParameterDepth σ n e q t).v 0 := by
    rw [degree_gate_parameter_depth_value C τ n 0 hA e q t ht,degree_gate_parameter_depth_value C σ n 0 hA e q t ht]
    unfold Catalog.degGateDepth
    simp only [ENNReal.ofReal_zero]
    have heq : degreeGateFixedTypeClock τ 0=degreeGateFixedTypeClock σ 0 := by
      funext q
      simp [degreeGateFixedTypeClock]
    rw [heq]
  exact tendsto_nhds_unique hS (hT.congr (fun n=>(hEqual n).symm))

theorem degree_gate_parameter_clamped_zero_type_independent (C : Catalog (E:=E) (T:=T)) (τ σ : T)
    (M L : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (hL : Tendsto (C.degreeGateParameterContinuousDepth σ) atTop (𝓝 L))
    (h S s : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h) :
    (∀ e q,(degreeGateParameterClampedHit M h S s e q).v 0=(degreeGateParameterClampedHit L h S s e q).v 0) ∧
    (∀ e,(C.degreeGateParameterClampedLog M h S s e).v 0=(C.degreeGateParameterClampedLog L h S s e).v 0) := by
  have hs : degreeGateWindowClamp S s∈Icc (0:ℝ) S := ⟨le_min hS (le_max_left _ _),min_le_left _ _⟩
  have ht := degree_gate_normal_time_in_closed_early h S _ hh hCut hs
  have hHit (e : E) (q : T) :
      (degreeGateParameterClampedHit M h S s e q).v 0=(degreeGateParameterClampedHit L h S s e q).v 0 :=
    degree_gate_parameter_zero_type_independent C τ σ M L hM hL e q _ ⟨ht.1,ht.2.le⟩
  refine ⟨hHit,?_⟩
  intro e
  unfold Catalog.degreeGateParameterClampedLog Catalog.degreeGateParameterNormalLog
  simp only [DegreeGateParameterJet.affineSum,DegreeGateParameterJet.logOneSub]
  congr 1
  apply sum_congr rfl
  intro q _
  exact congrArg (fun t=>Real.log (1-t)) (hHit e q)

end
end JSP960.BookPrivateCavity
