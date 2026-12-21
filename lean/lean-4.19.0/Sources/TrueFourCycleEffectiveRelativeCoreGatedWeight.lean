module

public import TrueFourCycleEffectiveRelativeCoreFaceWeight
public import TrueFourCycleEffectiveRelativeCoreGateZero
public import BookPrivateCavitySameMStaticTrueDegreeGateHostMovingBaselineActual
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory Filter JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology ENNReal
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

set_option maxHeartbeats 1400000 in
theorem effective_core_original_gated_face_weight
    (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (K : C(ClockWindow,(E×T)→ℝ)) (hK : Tendsto C.depthMap atTop (𝓝 K))
    {h S s : ℝ} (hs : s∈Set.Icc 0 S) (ht : degreeGateTime h s∈Set.Ico 0 1)
    (e : E) (a : T) (ha : a∈C.offers e)
    (hb : a∈C.offers (C.left e a)) (hc : a∈C.offers (C.right e a)) :
    let Z := C.degreeGateParameterClampedLog M h S s
    let Y := degreeGateParameterClampedHit M h S s
    (Real.exp (2*s)/h)*effectiveCoreTriangleWeight C (extendMap K) e a (degreeGateTime h s) =
      Real.exp ((C.degreeGateParameterFaceExponent Z Y e a).v 0)/h := by
  intro Z Y
  letI : Fact (ENNReal.ofReal (0:ℝ)≤1) := ⟨by simp⟩
  letI : Fact ((0:ℝ≥0∞)≤1) := ⟨by simp⟩
  have hPlainAt (b : ℝ≥0∞) (hb : b=0) [Fact (b≤1)] :
      Tendsto (C.degreeGateDepthMap τ b) atTop (𝓝 K) := by
    subst b
    exact effective_gate_zero_depthmap_converges_to_plain C τ K hK
  have hPlain := hPlainAt (ENNReal.ofReal (0:ℝ)) ENNReal.ofReal_zero
  have hTime : degreeGateWindowClamp S s=s := by
    unfold degreeGateWindowClamp
    rw [max_eq_right hs.1,min_eq_right hs.2]
  have h0 : (0:ℝ)∈Set.Icc 0 1 := by norm_num
  have hLog (f : E) : (Z f).v 0=C.degreeGateNormalLog K h f s := by
    unfold Z Catalog.degreeGateParameterClampedLog
    rw [hTime]
    exact degree_gate_parameter_normal_log_value C τ M hM 0 h0 K hPlain f h s ht
  have hHit (f : E) (q : T) : (Y f q).v 0=degreeGateNormalHit K h f q s := by
    unfold Y degreeGateParameterClampedHit
    rw [hTime]
    exact degree_gate_parameter_normal_hit_value C τ M hM 0 h0 K hPlain f q h s ⟨ht.1,ht.2.le⟩
  have hSmall (f : E) (q : T) (_hq : q∈C.offers f) : degreeGateNormalHit K h f q s<1 := by
    rw [←hHit]
    unfold Y degreeGateParameterClampedHit
    rw [hTime]
    exact degree_gate_parameter_normal_strict_hit C τ M hM h s ht f q 0 h0
  rw [effective_core_weight_eq_original_face_exp C K e a ha hb hc hSmall]
  congr 2
  unfold Catalog.degreeGateParameterFaceExponent Catalog.degreeGateParameterBranchExponent
  simp only [DegreeGateParameterJet.add,DegreeGateParameterJet.neg,DegreeGateParameterJet.logOneSub,hLog,hHit]
  ring

#print axioms effective_core_original_gated_face_weight
end
end JSP960.TrueFourCycle

