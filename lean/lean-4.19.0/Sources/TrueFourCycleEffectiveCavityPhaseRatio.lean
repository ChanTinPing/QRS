module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRootEquivalence
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Topology
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

def effectiveCavityPhaseRatio (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (h H : ℝ) (e : E) (t : ℝ) : ℝ :=
  let s := degreeGateWindowClamp H t
  Real.exp s * (C.degreeGateNativeTapeJet τ M e (degreeGateTime h s)).v 0

omit [Fintype E] [Fintype T] in
theorem effective_cavity_phase_ratio_continuous (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T)) (h H : ℝ) (e : E) :
    Continuous (effectiveCavityPhaseRatio C τ M h H e) := by
  unfold effectiveCavityPhaseRatio
  have hS : Continuous (degreeGateWindowClamp H) := by unfold degreeGateWindowClamp; fun_prop
  exact (Real.continuous_exp.comp hS).mul
    ((degree_gate_native_tape_jet_joint C τ M e).1.comp (continuous_const.prodMk (by fun_prop)))

/-- Log-profile controls the same private cavity ratio at every
horizon, including both endpoints and the constant extensions
used for the ordered-series global continuity premise. -/
theorem effective_cavity_phase_ratio_close (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    {h B : ℝ} (hh : 0<h) (hB : B≤1)
    (hLog : ∀ s∈Ioo 0 (degreeGateNormHorizon h),∀ e,
      |(C.degreeGateParameterClampedLog M h s s e).v 0|≤B)
    (e : E) (t : ℝ) :
    |effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e t - 1|≤2*B := by
  let H := degreeGateNormHorizon h
  let F := effectiveCavityPhaseRatio C τ M h H e
  have hH : 0 < H := by
    unfold H degreeGateNormHorizon
    exact div_pos (Real.log_pos (by linarith)) (by norm_num)
  have hOne (s : ℝ) (hs : s∈Ioo 0 H) : |F s-1|≤2*B := by
    let Z := C.degreeGateParameterClampedLog M h s s e
    have hZ : |Z.v 0|≤B := hLog s hs e
    have hVal :
      (C.degreeGateNativeTapeJet τ M e (degreeGateTime h s)).v 0 =
        (degreeGateSignedRootJet (if τ∈C.offers e then 1 else 0) s Z).v 0 :=
      (degree_gate_native_tape_jet_is_normalized_exp C τ M hM e h s s hh
        hs.1.le hs.2 ⟨hs.1.le,le_rfl⟩).1 (by norm_num)
    have hP : (degreeGateSignedRootJet (if τ∈C.offers e then 1 else 0) s Z).v 0 =
        Real.exp (-s) * Real.exp (Z.v 0) := by
      simp [degreeGateSignedRootJet,DegreeGateParameterJet.const,DegreeGateParameterJet.mul,
        degreeGateParameterAffineExp,DegreeGateParameterJet.affine,DegreeGateParameterJet.exp,Real.exp_add]
    have hClamp : degreeGateWindowClamp H s=s := by
      unfold degreeGateWindowClamp
      rw [max_eq_right hs.1.le,min_eq_right hs.2.le]
    unfold F effectiveCavityPhaseRatio
    dsimp only
    rw [hClamp,hVal,hP,←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    exact (Real.abs_exp_sub_one_le (hZ.trans hB)).trans (mul_le_mul_of_nonneg_left hZ (by norm_num))
  have hClosed : IsClosed {s | |F s-1|≤2*B} :=
    isClosed_le ((effective_cavity_phase_ratio_continuous C τ M h H e).sub continuous_const).abs
      continuous_const
  let s := degreeGateWindowClamp H t
  have hs : s∈Icc 0 H := by
    unfold s degreeGateWindowClamp
    exact ⟨le_min hH.le (le_max_left _ _), min_le_left _ _⟩
  have hs' : s∈closure (Ioo 0 H) := by rw [closure_Ioo hH.ne]; exact hs
  have hBound : |F s-1|≤2*B := closure_minimal (fun i hi=>hOne i hi) hClosed hs'
  have hClamp : degreeGateWindowClamp H s=s := by
    unfold degreeGateWindowClamp
    rw [max_eq_right hs.1,min_eq_right hs.2]
  change |F t-1|≤2*B
  have hEq : F s=F t := by
    change Real.exp (degreeGateWindowClamp H s) * _ = _
    unfold F effectiveCavityPhaseRatio
    rw [hClamp]
  rwa [hEq] at hBound

#print axioms effective_cavity_phase_ratio_close
end
end JSP960.TrueFourCycle
