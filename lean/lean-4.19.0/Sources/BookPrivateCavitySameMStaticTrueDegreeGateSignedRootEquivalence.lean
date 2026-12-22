module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRootTape
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterClampedRegular
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset Filter JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical Topology BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

set_option maxHeartbeats 550000 in
theorem degree_gate_native_tape_jet_is_normalized_exp (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (e : E) (h S s : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h)
    (hs : s∈Icc 0 S) :
    let J := C.degreeGateNativeTapeJet τ M e (degreeGateTime h s)
    let G := degreeGateSignedRootJet (if τ∈C.offers e then 1 else 0) s (C.degreeGateParameterClampedLog M h S s e)
    EqOn J.v G.v (Icc (0:ℝ) 1) ∧ EqOn J.d G.d (Icc (0:ℝ) 1) ∧
      EqOn J.dd G.dd (Icc (0:ℝ) 1) ∧ EqOn J.ddd G.ddd (Icc (0:ℝ) 1) := by
  intro J G
  let Z := C.degreeGateParameterClampedLog M h S s e
  let k : ℝ := if τ∈C.offers e then 1 else 0
  have hs' : degreeGateWindowClamp S s=s := by
    unfold degreeGateWindowClamp
    rw [max_eq_right hs.1,min_eq_right hs.2]
  have ht := degree_gate_normal_time_in_closed_early h S s hh hCut hs
  have hwJ := degree_gate_native_tape_jet_wellFormed C τ M hM e _ ⟨ht.1,ht.2.le⟩
  have hwZ := (degree_gate_parameter_clamped_wellFormed C τ M hM h S hh hS hCut).2 s e
  have hwG := degree_gate_signed_root_jet_wellFormed k s Z _ hwZ
  have hVal : EqOn J.v G.v (Icc (0:ℝ) 1) := by
    intro a ha
    have hHit (q : T) : (degreeGateParameterLimitAt M e q (degreeGateTime h s)).v a<1 :=
      degree_gate_parameter_normal_strict_hit C τ M hM h s ht e q a ha
    let Q := ∏ q∈C.offers e,(1-(degreeGateParameterLimitAt M e q (degreeGateTime h s)).v a)
    have hQ : 0<Q := prod_pos fun q _=>sub_pos.mpr (hHit q)
    have hL : Z.v a=s+Real.log Q := by
      unfold Z Catalog.degreeGateParameterClampedLog
      rw [hs']
      unfold Catalog.degreeGateParameterNormalLog
      rw [degree_gate_parameter_log_normalized _ _ _ _ (fun q _=>hHit q)]
      rfl
    rw [show J.v a=(C.degreeGateNativeTapeJet τ M e (degreeGateTime h s)).v a by rfl,
      degree_gate_native_tape_jet_value]
    change (if τ∈C.offers e then 1-a else 1)*Q=
      (Real.exp (-s))*((1+(-k)*a)*Real.exp (Z.v a))
    rw [hL,Real.exp_add,Real.exp_log hQ,Real.exp_neg]
    have he : (Real.exp s)⁻¹*(Real.exp s)=1 := inv_mul_cancel₀ (Real.exp_ne_zero _)
    rw [show (Real.exp s)⁻¹*((1+-k*a)*(Real.exp s*Q))=
      ((Real.exp s)⁻¹*(Real.exp s))*((1+-k*a)*Q) by ring,he,one_mul]
    by_cases hq : τ∈C.offers e <;> simp [hq,k,sub_eq_add_neg,add_comm]
  have hOpen := DegreeGateParameterJet.congr_on_open J G _ isOpen_Ioo hwJ hwG
    (hVal.mono Ioo_subset_Icc_self)
  have hJC := degree_gate_native_tape_jet_joint C τ M e
  have hGC : DegreeGateParameterJet.JointContinuous (fun t=>degreeGateSignedRootJet k s
      (C.degreeGateParameterClampedLog M h S t e)) := by
    unfold degreeGateSignedRootJet degreeGateParameterAffineExp
    apply DegreeGateParameterJet.mul_joint
    · exact DegreeGateParameterJet.const_joint _ ⟨continuous_const,continuous_const,continuous_const,continuous_const⟩
    · apply DegreeGateParameterJet.mul_joint
      · apply DegreeGateParameterJet.const_joint
        exact ⟨by unfold DegreeGateParameterJet.affine; fun_prop,continuous_const,continuous_const,continuous_const⟩
      · exact DegreeGateParameterJet.exp_joint _ (degree_gate_parameter_clamped_log_joint C τ M hM h S hh hS hCut e)
  refine ⟨hVal,?_,?_,?_⟩
  · exact degree_gate_eqOn_closed_of_open ((hJC.2.1.comp (continuous_id.prodMk (continuous_const (y:=degreeGateTime h s)))).continuousOn)
      ((hGC.2.1.comp (continuous_id.prodMk (continuous_const (y:=s)))).continuousOn) hOpen.1
  · exact degree_gate_eqOn_closed_of_open ((hJC.2.2.1.comp (continuous_id.prodMk (continuous_const (y:=degreeGateTime h s)))).continuousOn)
      ((hGC.2.2.1.comp (continuous_id.prodMk (continuous_const (y:=s)))).continuousOn) hOpen.2.1
  · exact degree_gate_eqOn_closed_of_open ((hJC.2.2.2.comp (continuous_id.prodMk (continuous_const (y:=degreeGateTime h s)))).continuousOn)
      ((hGC.2.2.2.comp (continuous_id.prodMk (continuous_const (y:=s)))).continuousOn) hOpen.2.2

end
end JSP960.BookPrivateCavity
