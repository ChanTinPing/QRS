module

public import BookPrivateCavitySameMStaticTrueDegreeGateForceBound
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral NormedSpace
open JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal BigOperators Topology Classical
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

theorem degree_gate_cavity_U_lt_one (C : Catalog (E := E) (T := T))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)]
    (M : C(ClockWindow,(E×T)→ℝ)) (hM : Tendsto (C.degreeGateDepthMap τ a) atTop (𝓝 M))
    (h S : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h)
    (s : ℝ) (i : C.GateMark) :
    C.degreeGateCavityU M h S s i<1 := by
  have hR : degreeGateWindowClamp S s∈Icc 0 S :=
    ⟨le_min hS (le_max_left _ _),min_le_left _ _⟩
  have ht := degree_gate_normal_time_in_closed_early h S _ hh hCut hR
  exact (degree_gate_limit_hit_bounds C τ a M hM i.1.1 i.1.2 ⟨_,ht.1,ht.2.le⟩).2.trans_lt ht.2

theorem degree_gate_genuine_clamped_stability (C : Catalog (E := E) (T := T))
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)] {W : ℝ} (hW₀ : 0≤W) (hW : ∀ e,(C.offers e).card≤W)
    (M : C(ClockWindow,(E×T)→ℝ)) (hM : Tendsto (C.degreeGateDepthMap τ a) atTop (𝓝 M))
    {h S r δ B P : ℝ} (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h)
    (hr0 : 0<r) (hr : r≤1/4) (hδ : 0≤δ) (hB : 0≤B) (hP : 0≤P)
    (hFew : ∀ e,(((C.degreeGateIncidence H).faces e).filter (fun i=>C.degreeGateIncidenceWeight τ a i≠1)).card≤3)
    (hOp : ∀ s∈Set.Icc 0 S, ‖exp ((-s) • (C.degreeGateIncidence H).transition h)‖≤P)
    (hCount : ∀ e,((C.offers e).card:ℝ)/h≤B)
    (hForce : ∀ e,|1-((C.offers e).card:ℝ)/h|≤δ)
    (hSmall : P*S*(δ+B*(3*(8*S/h)+400*r^2)+96/h)+8*S/h<r) :
    ∀ t∈Set.Icc 0 S,
      ‖C.degreeGateCavityZ M h S t‖+‖C.degreeGateCavityU M h S t‖≤
        P*S*(δ+B*(3*(8*S/h)+400*r^2)+96/h)+8*S/h := by
  let R := C.degreeGateIncidence H
  let Z := C.degreeGateCavityZ M h S
  let U := C.degreeGateCavityU M h S
  let J := C.degreeGateCavityForce H τ a h Z U
  let w := C.degreeGateIncidenceWeight τ a
  obtain ⟨hU,hZ⟩ := degree_gate_continuous_clamped C τ a M hM h S hh hS hCut
  obtain ⟨hI0,hZ0⟩ := degree_gate_normal_initial_zero C τ a hW₀ hW M hM h
  have h0 := degree_gate_windowClamp_eq (show (0:ℝ)∈Set.Icc 0 S from ⟨le_rfl,hS⟩)
  have hZU0 : Z 0=0 ∧ U 0=0 := by
    constructor <;> ext i
    · simp [Z,Catalog.degreeGateCavityZ,h0,hZ0]
    · simp [U,Catalog.degreeGateCavityU,h0,hI0]
  have hUC (i : C.GateMark) : Continuous (fun s=>U s i) := (continuous_apply i).comp hU
  have hZC (e : E) : Continuous (fun s=>Z s e) := (continuous_apply e).comp hZ
  have hNZ (i : C.GateMark) (s : ℝ) : 1-U s i≠0 :=
    (sub_pos.mpr (degree_gate_cavity_U_lt_one C τ a M hM h S hh hS hCut s i)).ne'
  have hFW (i : C.GateMark) : Continuous (fun s=>cavityFaceWeight (Z s (R.left i)) (Z s (R.right i))
      (U s (R.selfMark i)) (U s (R.leftMark i)) (U s (R.rightMark i))) := by
    unfold cavityFaceWeight
    exact (Real.continuous_exp.comp ((hZC _).add (hZC _))).div
      (((continuous_const.sub (hUC _)).mul (continuous_const.sub (hUC _))).mul (continuous_const.sub (hUC _)))
      (fun s=>mul_ne_zero (mul_ne_zero (hNZ _ _) (hNZ _ _)) (hNZ _ _))
  have hJc : Continuous J := by
    apply continuous_pi
    intro e
    change Continuous (fun s=>-(∑ i∈R.faces e,(w i-1)*
      cavityFaceWeight (Z s (R.left i)) (Z s (R.right i)) (U s (R.selfMark i))
        (U s (R.leftMark i)) (U s (R.rightMark i)))/h)
    exact (continuous_finsetSum _ (fun i _=>continuous_const.mul (hFW i))).neg.div_const _
  have hFc : Continuous (fun s=>R.forcing h (Z s) (U s)+J s) := by
    apply Continuous.add _ hJc
    apply continuous_pi
    intro e
    unfold PrivateIncidence.forcing
    exact continuous_const.sub ((continuous_finsetSum _ fun i _=>
      (hFW i).sub ((continuous_const.add (hZC _)).add (hZC _))).div_const _)
  apply private_gated_cavity_stability_from_interior R Z U J w hh hr0 hr hδ hB hP hS
    (show 0≤96/h by positivity)
    (fun s _ hBall=>degree_gate_clamped_force_bound C H τ a h hh Z U s r hr0.le hr hBall hFew)
    (fun i=>degree_gate_child_weight_unit C τ a i.1.1 i.1.2)
    hZ hU hZU0.1 hZU0.2 hOp
    (fun e=>by rw [degree_gate_incidence_face_card C H]; exact hCount e)
    (fun e=>by rw [degree_gate_incidence_face_card C H]; exact hForce e)
    (fun s hs=>(degree_gate_clamped_ode C H τ a hW₀ hW M hM h S s hh hCut hs).1)
    (fun s hs=>(degree_gate_clamped_ode C H τ a hW₀ hW M hM h S s hh hCut hs).2)
    _ _ hSmall
  · intro t ht i
    apply Continuous.intervalIntegrable
    apply continuous_const.mul
    unfold PrivateIncidence.inside cavityChildWeight
    exact ((Real.continuous_exp.comp ((hZC _).add (hZC _))).div
      ((continuous_const.sub (hUC _)).mul (continuous_const.sub (hUC _)))
      (fun s=>mul_ne_zero (hNZ _ _) (hNZ _ _))).div_const _
  · intro t ht
    apply Continuous.intervalIntegrable
    let +nondep : NormedAlgebra ℚ (ResourceOp E) := NormedAlgebra.restrictScalars ℚ ℝ _
    have hE : Continuous (fun s : ℝ=>exp ((-(t-s)) • R.transition h)) :=
      NormedSpace.exp_continuous.comp (by fun_prop)
    exact hE.clm_apply hFc

end
end JSP960.BookPrivateCavity
