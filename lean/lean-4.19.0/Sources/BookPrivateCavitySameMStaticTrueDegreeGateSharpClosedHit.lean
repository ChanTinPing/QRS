module

public import BookPrivateCavitySameMStaticTrueDegreeGateSharpHit
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral NormedSpace
open JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal BigOperators Topology Classical
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

theorem degree_gate_true_closed_sharp_hits (C : Catalog (E := E) (T := T))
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
    ∀ t∈Set.Icc 0 S,∀ i : C.GateMark,
      0≤degreeGateNormalHit M h i.1.1 i.1.2 t ∧
      degreeGateNormalHit M h i.1.1 i.1.2 t≤8*t/h := by
  intro S t ht i
  have hS : 0<S := degree_gate_normal_horizon_pos h hh
  have hC := degree_gate_continuous_normal_hit M h i.1.1 i.1.2
  have hClosed : IsClosed {s | 0≤degreeGateNormalHit M h i.1.1 i.1.2 s ∧
      degreeGateNormalHit M h i.1.1 i.1.2 s≤8*s/h} :=
    (isClosed_le continuous_const hC).inter (isClosed_le hC (by fun_prop))
  have hSmallT (s : ℝ) (hs : s∈Set.Ico 0 S) :
      degreeGateCavityError h s r δ B P<r :=
    (degree_gate_cavity_error_mono h r δ B P hh hδ hB hP hs.1 hs.2.le).trans_lt hSmall
  have hGood : Set.Ico (0:ℝ) S ⊆ {s | 0≤degreeGateNormalHit M h i.1.1 i.1.2 s ∧
      degreeGateNormalHit M h i.1.1 i.1.2 s≤8*s/h} := by
    intro s hs
    have hBall (v : ℝ) (hv : v∈Set.Icc 0 s) :
        ‖C.degreeGateCavityZ M h s v‖+‖C.degreeGateCavityU M h s v‖≤r :=
      (degree_gate_genuine_clamped_stability C H τ a hW₀ hW M hM hh hs.1 hs.2
        hr0 hr hδ hB hP hFew (fun y hy=>hOp y ⟨hy.1,hy.2.trans hs.2.le⟩)
        hCount hForce (hSmallT s hs) v hv).trans (hSmallT s hs).le
    exact degree_gate_sharp_clamped_hit C H τ a hW₀ hW M hM hh hs.1 hs.2 hr hBall s ⟨hs.1,le_rfl⟩ i
  apply hClosed.closure_subset
  apply closure_mono hGood
  rwa [closure_Ico hS.ne]
end
end JSP960.BookPrivateCavity
