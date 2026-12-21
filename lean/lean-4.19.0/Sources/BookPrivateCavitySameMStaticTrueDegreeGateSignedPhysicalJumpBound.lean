module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRootPhysicalEndpoints
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRootEquivalence
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Topology Classical ENNReal BigOperators Interval
noncomputable section

theorem degree_gate_signed_root_jet_first (k s a : ℝ) (Z : DegreeGateParameterJet) :
    (degreeGateSignedRootJet k s Z).d a=Real.exp (-s+Z.v a)*((1-a*k)*Z.d a-k) := by
  simp only [degreeGateSignedRootJet,DegreeGateParameterJet.const,DegreeGateParameterJet.mul,
    degreeGateParameterAffineExp,DegreeGateParameterJet.affine,DegreeGateParameterJet.exp,
    zero_mul,mul_zero,zero_add,add_zero,Real.exp_add]
  ring

theorem degree_gate_native_tape_root_jump_budget {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]
    (C : Catalog (E:=E) (T:=T)) (τ : T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h Ξ L R : ℝ) (hh : 0<h) (hΞ : 0≤Ξ) :
    let H := degreeGateNormHorizon h
    let J := fun (e : E) (s : ℝ)=>C.degreeGateNativeTapeJet τ M e (degreeGateTime h s)
    let k := fun e=>if τ∈C.offers e then (1:ℝ) else 0
    (∑ e,k e)≤R→
    (∀ s∈Ioo 0 H,∀ a∈Icc (0:ℝ) 1,∀ e,Real.exp ((C.degreeGateParameterClampedLog M h s s e).v a)≤Ξ)→
    (∀ s∈Ioo 0 H,∀ a∈Icc (0:ℝ) 1,∑ e,|(C.degreeGateParameterClampedLog M h s s e).d a|≤L)→
    (∑ e,|(J e H).v 1-(J e H).v 0|)≤Real.exp (-H)*(Ξ*(L+R)) := by
  intro H J k hR hBase hLog
  have hH : 0<H := by unfold H degreeGateNormHorizon; exact div_pos (Real.log_pos (by linarith)) (by norm_num)
  have hD (s : ℝ) (hs : s∈Ioo 0 H) (a : ℝ) (ha : a∈Set.Icc (0:ℝ) 1) :
      (∑ e,|(J e s).d a|)≤Real.exp (-s)*(Ξ*(L+R)) := by
    let Z := fun e=>C.degreeGateParameterClampedLog M h s s e
    have hAt (e : E) : (J e s).d a=(degreeGateSignedRootJet (k e) s (Z e)).d a :=
      (degree_gate_native_tape_jet_is_normalized_exp C τ M hM e h s s hh hs.1.le hs.2 ⟨hs.1.le,le_rfl⟩).2.1 ha
    have hOne (e : E) : |(J e s).d a|≤(Real.exp (-s)*Ξ)*(|(Z e).d a|+k e) := by
      rw [hAt,degree_gate_signed_root_jet_first,abs_mul,Real.exp_add]
      have hk : 0≤k e := by dsimp only [k]; split_ifs <;> norm_num
      have hK : |1-a*k e|≤1 := by dsimp only [k]; split_ifs <;> simp [abs_of_nonneg,ha.1,ha.2]
      have hX : |(1-a*k e)*(Z e).d a-k e|≤|(Z e).d a|+k e := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul,abs_of_nonneg hk]
        exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) hK) _
      rw [abs_of_nonneg (by positivity : 0≤Real.exp (-s)*Real.exp ((Z e).v a))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hBase s hs a ha e) (Real.exp_nonneg _)) hX (abs_nonneg _) (by positivity)
    refine (sum_le_sum (fun e _=>hOne e)).trans ?_
    rw [←mul_sum,sum_add_distrib,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add (hLog s hs a ha) hR) (mul_nonneg (Real.exp_nonneg _) hΞ)
  have hDF (a : ℝ) (ha : a∈Set.Icc (0:ℝ) 1) : (∑ e,|(J e H).d a|)≤Real.exp (-H)*(Ξ*(L+R)) := by
    have hCont : Continuous (fun s=>∑ e,|(J e s).d a|) := by
      apply continuous_finset_sum
      intro e _
      exact ((degree_gate_native_tape_jet_joint C τ M e).2.1.comp (continuous_const.prodMk (by fun_prop))).abs
    have hClosed : IsClosed {s | (∑ e,|(J e s).d a|)≤Real.exp (-s)*(Ξ*(L+R))} :=
      isClosed_le hCont ((Real.continuous_exp.comp continuous_id.neg).mul continuous_const)
    have hMember : H∈closure (Ioo 0 H) := by rw [closure_Ioo hH.ne]; exact ⟨hH.le,le_rfl⟩
    exact closure_minimal (fun s hs=>hD s hs a ha) hClosed hMember
  have ht1 : degreeGateTime h H=1 := degree_gate_normal_time_final h hh
  have hw (e : E) : (J e H).WellFormed (Ioo (0:ℝ) 1) := by
    change (C.degreeGateNativeTapeJet τ M e (degreeGateTime h H)).WellFormed _
    rw [ht1]
    exact degree_gate_native_tape_jet_wellFormed C τ M hM e 1 (by norm_num)
  have hDc (e : E) : Continuous ((J e H).d) :=
    (degree_gate_native_tape_jet_joint C τ M e).2.1.comp (continuous_id.prodMk continuous_const)
  have hFTC (e : E) : (J e H).v 1-(J e H).v 0=∫ a in (0:ℝ)..1,(J e H).d a := by
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    · exact ((degree_gate_native_tape_jet_joint C τ M e).1.comp (continuous_id.prodMk continuous_const)).continuousOn
    · exact fun a ha=>(hw e a ha).1
    · exact (hDc e).intervalIntegrable 0 1
  simp_rw [hFTC]
  refine (sum_le_sum (fun e _=>intervalIntegral.abs_integral_le_integral_abs zero_le_one)).trans ?_
  rw [←intervalIntegral.integral_finset_sum (fun e _=>(hDc e).abs.intervalIntegrable 0 1)]
  refine (intervalIntegral.integral_mono_on zero_le_one
    ((continuous_finset_sum _ (fun e _=>(hDc e).abs)).intervalIntegrable 0 1)
    intervalIntegrable_const hDF).trans_eq ?_
  simp

end
end JSP960.BookPrivateCavity
