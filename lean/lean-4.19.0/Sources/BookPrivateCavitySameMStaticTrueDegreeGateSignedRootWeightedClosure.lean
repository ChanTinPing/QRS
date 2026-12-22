module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRootClosedBound
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Filter Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Topology BigOperators Classical
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

set_option maxHeartbeats 800000 in
theorem degree_gate_native_tape_weighted_closed_signed_bound (C : Catalog (E:=E) (T:=T))
    (M : T→C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : ∀ τ,Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 (M τ)))
    (e : E) (h σ ε : ℝ) (hh : 0<h) (hε : 0≤ε) :
    let H := degreeGateNormHorizon h
    let J := fun (τ : T) (s : ℝ)=>C.degreeGateNativeTapeJet τ (M τ) e (degreeGateTime h s)
    (∀ s∈Ioo 0 H,|∑ τ,(J τ s).dd 0|≤Real.exp (-s)*σ)→
    (∀ s∈Ioo 0 H,∀ a∈Icc (0:ℝ) 1,∑ τ,|(J τ s).ddd a|≤Real.exp (-s)*ε)→
    ∀ a∈Icc (0:ℝ) 1,|∑ τ,(J τ H).dd a|≤Real.exp (-H)*(σ+ε) := by
  intro H J hZero hThird a ha
  have hH : 0<H := by
    unfold H degreeGateNormHorizon
    exact div_pos (Real.log_pos (by linarith)) (by norm_num)
  have hCont (s : ℝ) (τ : T) : Continuous (J τ s).dd :=
    (degree_gate_native_tape_jet_joint C τ (M τ) e).2.2.1.comp
      (continuous_id.prodMk (continuous_const (y:=degreeGateTime h s)))
  have hSBound (s : ℝ) (hs : s∈Ioo 0 H) : |∑ τ,(J τ s).dd a|≤Real.exp (-s)*(σ+ε) := by
    have ht := degree_gate_normal_time_in_closed_early h s s hh hs.2 ⟨hs.1.le,le_rfl⟩
    have hJ (τ : T) := degree_gate_native_tape_jet_wellFormed C τ (M τ) (hM τ) e _ ⟨ht.1,ht.2.le⟩
    have h := degree_gate_signed_curvature_gate_extend (univ:Finset T) (fun τ=>(J τ s).dd) (fun τ=>(J τ s).ddd)
      (Real.exp (-s)*ε) (Real.exp (-s)*σ) (by positivity)
      (fun b hb=>by rw [Real.norm_eq_abs]; exact (abs_sum_le_sum_abs _ _).trans (hThird s hs b hb))
      (fun b hb=>HasDerivAt.fun_sum (fun τ _=>(hJ τ b hb).2.2))
      (continuousOn_finsetSum _ (fun τ _=>(hCont s τ).continuousOn))
      (hZero s hs) a ha
    exact h.trans_eq (by ring)
  have hSc : Continuous (fun s=>∑ τ,(J τ s).dd a) := by
    apply continuous_finsetSum
    intro τ _
    exact (degree_gate_native_tape_jet_joint C τ (M τ) e).2.2.1.comp
      (continuous_const.prodMk (by fun_prop))
  have hClosed : IsClosed {s | |∑ τ,(J τ s).dd a|≤Real.exp (-s)*(σ+ε)} :=
    isClosed_le hSc.abs (Real.continuous_exp.comp continuous_id.neg |>.mul continuous_const)
  have hMember : H∈closure (Ioo 0 H) := by rw [closure_Ioo hH.ne]; exact ⟨hH.le,le_rfl⟩
  exact closure_minimal (fun ⦃s⦄ hs => hSBound s hs) hClosed hMember

end
end JSP960.BookPrivateCavity
