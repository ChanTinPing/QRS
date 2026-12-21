module

public import BookPrivateCavitySameMStaticTrueDegreeGateClosedStability
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral NormedSpace
open JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal BigOperators Topology Classical
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

theorem degree_gate_sharp_clamped_hit (C : Catalog (E := E) (T := T))
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)] {W : ℝ} (hW₀ : 0≤W) (hW : ∀ e,(C.offers e).card≤W)
    (M : C(ClockWindow,(E×T)→ℝ)) (hM : Tendsto (C.degreeGateDepthMap τ a) atTop (𝓝 M))
    {h S r : ℝ} (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h) (hr : r≤1/4)
    (hBall : ∀ s∈Set.Icc 0 S,‖C.degreeGateCavityZ M h S s‖+‖C.degreeGateCavityU M h S s‖≤r) :
    ∀ t∈Set.Icc 0 S,∀ i : C.GateMark,
      0≤degreeGateNormalHit M h i.1.1 i.1.2 t ∧
        degreeGateNormalHit M h i.1.1 i.1.2 t≤8*t/h := by
  intro t ht i
  let R := C.degreeGateIncidence H
  let Z := C.degreeGateCavityZ M h S
  let U := C.degreeGateCavityU M h S
  let w := C.degreeGateIncidenceWeight τ a i
  have hUC := (degree_gate_continuous_clamped C τ a M hM h S hh hS hCut).1
  have hZC := (degree_gate_continuous_clamped C τ a M hM h S hh hS hCut).2
  have hDeriv (s : ℝ) (hs : s∈Set.Ioo 0 t) :
      HasDerivAt (fun s=>U s i) (w*R.inside h Z U i s) s :=
    (degree_gate_clamped_ode C H τ a hW₀ hW M hM h S s hh hCut
      ⟨hs.1,hs.2.trans_le ht.2⟩).2 i
  have hU0 : U 0 i=0 := by
    have h0 := degree_gate_windowClamp_eq (show (0:ℝ)∈Set.Icc 0 S from ⟨le_rfl,hS⟩)
    change degreeGateNormalHit M h i.1.1 i.1.2 (degreeGateWindowClamp S 0)=0
    rw [h0]
    exact (degree_gate_normal_initial_zero C τ a hW₀ hW M hM h).1 i.1.1 i.1.2
  have hCon (e : E) : Continuous (fun s=>Z s e) := (continuous_apply e).comp hZC
  have hUCon (j : C.GateMark) : Continuous (fun s=>U s j) := (continuous_apply j).comp hUC
  have hNZ (j : C.GateMark) (s : ℝ) : 1-U s j≠0 :=
    (sub_pos.mpr (degree_gate_cavity_U_lt_one C τ a M hM h S hh hS hCut s j)).ne'
  have hIC : Continuous (fun s=>w*R.inside h Z U i s) := by
    apply continuous_const.mul
    unfold PrivateIncidence.inside cavityChildWeight
    exact ((Real.continuous_exp.comp ((hCon _).add (hCon _))).div
      ((continuous_const.sub (hUCon _)).mul (continuous_const.sub (hUCon _)))
      (fun s=>mul_ne_zero (hNZ _ _) (hNZ _ _))).div_const _
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hUCon i).continuousOn hDeriv (hIC.intervalIntegrable _ _)
  rw [hU0,sub_zero] at hEq
  have hW (s : ℝ) (hs : s∈Set.Icc 0 t) :
      0≤w*R.inside h Z U i s ∧ w*R.inside h Z U i s≤8/h := by
    have hz (e : E) : |Z s e|≤r :=
      (norm_le_pi_norm (Z s) e).trans (by linarith only [hBall s ⟨hs.1,hs.2.trans ht.2⟩,norm_nonneg (U s)])
    have hu (j : C.GateMark) : |U s j|≤r :=
      (norm_le_pi_norm (U s) j).trans (by linarith only [hBall s ⟨hs.1,hs.2.trans ht.2⟩,norm_nonneg (Z s)])
    have hw := degree_gate_child_weight_unit C τ a i.1.1 i.1.2
    have hIn := cavityChild_weight_bounded hr (hz (R.markLeft i)) (hz (R.markRight i))
      (hu (R.markLeftChild i)) (hu (R.markRightChild i))
    unfold PrivateIncidence.inside
    have hN := div_nonneg hIn.1 hh.le
    exact ⟨mul_nonneg hw.1 hN,(mul_le_of_le_one_left hN hw.2).trans (div_le_div_of_nonneg_right hIn.2 hh.le)⟩
  have hTurn : U t i=degreeGateNormalHit M h i.1.1 i.1.2 t := by
    change degreeGateNormalHit M h i.1.1 i.1.2 (degreeGateWindowClamp S t)=_
    rw [degree_gate_windowClamp_eq ht]
  rw [←hTurn,←hEq]
  constructor
  · exact integral_nonneg ht.1 (fun s hs=>(hW s hs).1)
  · have hhT := integral_mono_on ht.1 (hIC.intervalIntegrable (μ:=volume) 0 t) (_root_.intervalIntegrable_const (c:=8/h))
      (fun s hs=>(hW s hs).2)
    simpa [intervalIntegral.integral_const,smul_eq_mul,div_eq_mul_inv,mul_comm,mul_left_comm] using hhT
end
end JSP960.BookPrivateCavity
