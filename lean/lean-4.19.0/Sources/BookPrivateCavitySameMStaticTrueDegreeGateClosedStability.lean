module

public import BookPrivateCavitySameMStaticTrueDegreeGateGenuineStability
public import BookPrivateCavitySameMStaticTrueDegreeGateNativeForce
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral NormedSpace
open JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal BigOperators Topology Classical
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

def degreeGateCavityError (h S r δ B P : ℝ) : ℝ :=
  P*S*(δ+B*(3*(8*S/h)+400*r^2)+96/h)+8*S/h

theorem degree_gate_cavity_error_mono (h r δ B P : ℝ) (hh : 0<h) (hδ : 0≤δ) (hB : 0≤B) (hP : 0≤P)
    {t S : ℝ} (ht : 0≤t) (hTS : t≤S) :
    degreeGateCavityError h t r δ B P ≤ degreeGateCavityError h S r δ B P := by
  unfold degreeGateCavityError
  have hS := ht.trans hTS
  gcongr

theorem degree_gate_true_closed_window (C : Catalog (E := E) (T := T))
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)] {W : ℝ} (hW₀ : 0≤W) (hW : ∀ e,(C.offers e).card≤W)
    (M : C(ClockWindow,(E×T)→ℝ)) (hM : Tendsto (C.degreeGateDepthMap τ a) atTop (𝓝 M))
    {h r δ B P : ℝ} (hh : 0<h) (hr0 : 0<r) (hr : r≤1/4)
    (hδ : 0≤δ) (hB : 0≤B) (hP : 0≤P)
    (hFew : ∀ e,(((C.degreeGateIncidence H).faces e).filter (fun i=>C.degreeGateIncidenceWeight τ a i≠1)).card≤3)
    (hOp : ∀ s∈Set.Icc 0 (degreeGateNormHorizon h), ‖exp ℝ ((-s) • (C.degreeGateIncidence H).transition h)‖≤P)
    (hCount : ∀ e,((C.offers e).card:ℝ)/h≤B)
    (hForce : ∀ e,|1-((C.offers e).card:ℝ)/h|≤δ)
    (hSmall : degreeGateCavityError h (degreeGateNormHorizon h) r δ B P<r) :
    let S := degreeGateNormHorizon h
    let η := degreeGateCavityError h S r δ B P
    (∀ t∈Set.Icc 0 S,∀ i : C.GateMark, |degreeGateNormalHit M h i.1.1 i.1.2 t|≤η) ∧
    (∀ t∈Set.Icc 0 S,∀ e,
      Real.exp (-η)≤Real.exp t*degreeGateRegularProduct (C.offers e) (degreeGateNormalHit M h e) t ∧
        Real.exp t*degreeGateRegularProduct (C.offers e) (degreeGateNormalHit M h e) t≤Real.exp η) := by
  intro S η
  have hS : 0<S := degree_gate_normal_horizon_pos h hh
  have hBefore (t : ℝ) (ht : t∈Set.Ico 0 S) :
      ‖C.degreeGateCavityZ M h t t‖+‖C.degreeGateCavityU M h t t‖≤η := by
    have hErr := degree_gate_cavity_error_mono h r δ B P hh hδ hB hP ht.1 ht.2.le
    exact (degree_gate_genuine_clamped_stability C H τ a hW₀ hW M hM hh ht.1 ht.2
      hr0 hr hδ hB hP hFew (fun s hs=>hOp s ⟨hs.1,hs.2.trans ht.2.le⟩) hCount hForce
      (hErr.trans_lt hSmall) t ⟨ht.1,le_rfl⟩).trans hErr
  have hClos : closure (Set.Ico (0:ℝ) S)=Set.Icc 0 S := closure_Ico hS.ne
  constructor
  · intro t ht i
    have hC := (degree_gate_continuous_normal_hit M h i.1.1 i.1.2).abs
    have hSet : Set.Ico (0:ℝ) S ⊆ {s | |degreeGateNormalHit M h i.1.1 i.1.2 s|≤η} := by
      intro s hs
      have hNorm := norm_le_pi_norm (C.degreeGateCavityU M h s s) i
      have hn := degree_gate_windowClamp_eq (show s∈Set.Icc 0 s from ⟨hs.1,le_rfl⟩)
      have hWanted : |C.degreeGateCavityU M h s s i|≤η :=
        hNorm.trans (by linarith only [hBefore s hs,norm_nonneg (C.degreeGateCavityZ M h s s)])
      simpa only [Catalog.degreeGateCavityU,hn] using hWanted
    apply (isClosed_le hC continuous_const).closure_subset
    apply closure_mono hSet
    rwa [hClos]
  · intro t ht e
    let F s := Real.exp s*degreeGateRegularProduct (C.offers e) (degreeGateNormalHit M h e) s
    have hF : Continuous F := Real.continuous_exp.mul
      (continuous_finset_prod _ fun q _=>continuous_const.sub (degree_gate_continuous_normal_hit M h e q))
    have hSet : Set.Ico (0:ℝ) S ⊆ {s | Real.exp (-η)≤F s ∧ F s≤Real.exp η} := by
      intro s hs
      have hNorm := norm_le_pi_norm (C.degreeGateCavityZ M h s s) e
      have hn := degree_gate_windowClamp_eq (show s∈Set.Icc 0 s from ⟨hs.1,le_rfl⟩)
      have hWanted : |C.degreeGateNormalLog M h e s|≤η := by
        simpa only [Catalog.degreeGateCavityZ,hn] using
          (hNorm.trans (by linarith only [hBefore s hs,norm_nonneg (C.degreeGateCavityU M h s s)]) :
            |C.degreeGateCavityZ M h s s e|≤η)
      have hG (q : T) : degreeGateNormalHit M h e q s<1 := by
        have hr := degree_gate_normal_time_in_closed_early h s s hh hs.2 ⟨hs.1,le_rfl⟩
        exact (degree_gate_limit_hit_bounds C τ a M hM e q ⟨_,hr.1,hr.2.le⟩).2.trans_lt hr.2
      have hEq : F s=Real.exp (C.degreeGateNormalLog M h e s) := by
        unfold F Catalog.degreeGateNormalLog degreeGateRegularLog
        rw [Real.exp_add,Real.exp_log]
        exact Finset.prod_pos (fun q _=>sub_pos.mpr (hG q))
      change Real.exp (-η)≤F s ∧ F s≤Real.exp η
      rw [hEq]
      exact ⟨Real.exp_le_exp.mpr (abs_le.mp hWanted).1, Real.exp_le_exp.mpr (abs_le.mp hWanted).2⟩
    have hC : IsClosed {s | Real.exp (-η)≤F s ∧ F s≤Real.exp η} :=
      (isClosed_le continuous_const hF).inter (isClosed_le hF continuous_const)
    apply hC.closure_subset
    apply closure_mono hSet
    rwa [hClos]

end
end JSP960.BookPrivateCavity
