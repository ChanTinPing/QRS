module

public import TrueFourCycleEffectiveCavityPhaseSemantics
public import BookPrivateCavityLimit
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set MeasureTheory JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Topology ENNReal Interval Classical
noncomputable section

set_option maxHeartbeats 3300000 in
/-- At gating parameter zero the gated regular hit already inspects
one terminal clock even at depth zero. The exact map bridge is
therefore depth n+1, not depth n. Its cofinal shift is harmless only
when taking the common private field limit. -/
theorem effective_proxy_zero_gated_depth_shift
    {E T : Type} [DecidableEq T] (Γ : Catalog (E:=E) (T:=T)) (τ : T) (n : ℕ)
    (e : E) (q : T) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    Γ.degGateDepth τ (0:ℝ≥0∞) n e q t=Γ.depthHit (n+1) e q t := by
  letI : Fact ((0:ℝ≥0∞)≤1) := ⟨by norm_num⟩
  induction n generalizing e q t with
  | zero =>
    unfold Catalog.degGateDepth
    rw [degree_gate_regular_hit_toReal_integral Γ _ 0 e q t
      (fun b=>degree_gate_regular_mass_continuous Γ τ 0 0 b (some q)),clipTime_of_mem ht]
    simp only [Catalog.depthHit,zero_sub,sub_zero,Catalog.omit,Finset.prod_const_one]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ht.1] at hx
    dsimp only
    rw [degree_gate_zero_native_mass_equals_private Γ τ 0 (Γ.left e q) (some q) x ⟨hx.1,hx.2.trans ht.2⟩,
      degree_gate_zero_native_mass_equals_private Γ τ 0 (Γ.right e q) (some q) x ⟨hx.1,hx.2.trans ht.2⟩]
    simp [Catalog.tapeSurvives]
  | succ n ih =>
    rw [degree_gate_depth_step Γ τ 0 n e q t ht,Catalog.depthHit]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ht.1] at hx
    have hx' : x∈Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans ht.2⟩
    unfold Catalog.degreeGateWeighted Catalog.degreeGateChildWeight Catalog.omit
    simp_rw [ih _ _ x hx',tsub_zero,ENNReal.toReal_one,ite_self,one_mul]

theorem effective_proxy_zero_gated_depth_map_shift
    {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]
    (Γ : Catalog (E:=E) (T:=T)) (τ : T) [Fact ((0:ℝ≥0∞)≤1)] (n : ℕ) :
    Γ.degreeGateDepthMap τ (0:ℝ≥0∞) n=Γ.depthMap (n+1) := by
  ext t j
  exact effective_proxy_zero_gated_depth_shift Γ τ n j.1 j.2 t t.property

#print axioms effective_proxy_zero_gated_depth_shift
#print axioms effective_proxy_zero_gated_depth_map_shift
end
end JSP960.TrueFourCycle
