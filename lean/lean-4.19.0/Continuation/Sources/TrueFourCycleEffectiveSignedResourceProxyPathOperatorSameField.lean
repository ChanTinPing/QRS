module

public import TrueFourCycleEffectiveSignedResourceProxyPathZeroFieldShift
public import TrueFourCycleEffectiveCavityPhaseUnique
public import TrueFourCycleEffectiveLinkTimeRecovered
public import TrueFourCycleEffectiveSignedPrefixNativeLife
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set MeasureTheory JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Topology Interval ENNReal Classical
noncomputable section

/-- The private field obtained as the literal suffix depth-map limit
is the same profile used in the signed matrix operator. The proof
uses the cofinal *one-depth shift* at zero perturbation; it does not
infer equality merely because each profile is close to Q. -/
theorem effective_proxy_operator_is_same_private_field
    {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]
    (Γ : Catalog (E:=E) (T:=T)) (τ : T)
    (K : C(ClockWindow,(E×T)→ℝ)) (hK : Tendsto Γ.depthMap atTop (𝓝 K))
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (Γ.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    {D u : ℝ} (hD : 0<D) (hu : u∈Icc 0 (degreeGateNormHorizon D)) (e : E) :
    Γ.survive (extendMap K) e (effectiveLinkPhysicalTime D u)=
      Real.exp (-u)*effectiveCavityPhaseRatio Γ τ M D (degreeGateNormHorizon D) e u := by
  letI : Fact (ENNReal.ofReal (0:ℝ)≤1) := ⟨by norm_num⟩
  letI : Fact ((0 : ℝ≥0∞) ≤ 1) := ⟨by norm_num⟩
  have hShift : Tendsto (Γ.degreeGateDepthMap τ (ENNReal.ofReal (0:ℝ))) atTop (𝓝 K) := by
    have H := hK.comp (tendsto_add_atTop_nat 1)
    apply H.congr
    intro n
    dsimp only [Function.comp_apply]
    have hh := effective_proxy_zero_gated_depth_map_shift Γ τ n
    simpa only [ENNReal.ofReal_zero] using hh.symm
  let t := degreeGateTime D u
  have ht : t∈Icc (0:ℝ) 1 := effective_log_phase_is_physical hD hu
  have hF (q : T) :
      (degreeGateParameterLimitAt M e q t).v 0=extendMap K e q t :=
    degree_gate_parameter_limit_value Γ τ M hM 0 (by norm_num) K hShift e q t ht
  unfold effectiveCavityPhaseRatio
  rw [degree_gate_windowClamp_eq hu,←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  change Γ.survive (extendMap K) e t=(Γ.degreeGateNativeTapeJet τ M e t).v 0
  rw [degree_gate_native_tape_jet_value]
  simp only [hF,sub_zero,ite_self,one_mul,Catalog.survive]

#print axioms effective_proxy_operator_is_same_private_field
end
end JSP960.TrueFourCycle
