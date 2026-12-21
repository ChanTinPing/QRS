module

public import TrueFourCycleEffectiveSignedResourceProxyNativeBaseline
public import TrueFourCycleEffectiveRelativeCoreCommonMarginal
@[expose] public section

namespace JSP960.TrueFourCycle
open Set JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 2500000 in
/-- Sharper private marginal band needed by the proxy bootstrap. The
coarser factor-two band is inadequate for the passive 2Q cap. -/
theorem effective_proxy_private_band_closed {E T : Type} [DecidableEq T]
    (C : Catalog (E:=E) (T:=T)) (K : C(ClockWindow,(E×T)→ℝ)) (e : E)
    {D S : ℝ} (hS : 0<S)
    (hLog : ∀ s∈Ico 0 S,|C.degreeGateNormalLog K D e s|≤1/32)
    (hHit : ∀ s∈Ico 0 S,∀ q∈C.offers e,degreeGateNormalHit K D e q s<1) :
    ∀ s∈Icc 0 S,(31/32)*Real.exp (-s)≤C.survive (extendMap K) e (degreeGateTime D s) ∧
      C.survive (extendMap K) e (degreeGateTime D s)≤(32/31)*Real.exp (-s) := by
  let m := fun s=>C.survive (extendMap K) e (degreeGateTime D s)
  have ht : Continuous (degreeGateTime D) := by unfold degreeGateTime; fun_prop
  have hm : Continuous m :=
    (effective_core_survive_continuous C _ (continuous_extendMap K) e).comp ht
  have he : Continuous (fun s : ℝ=>Real.exp (-s)) := Real.continuous_exp.comp continuous_neg
  have hb : IsClosed {s | (31/32)*Real.exp (-s)≤ m s ∧ m s≤(32/31)*Real.exp (-s)} :=
    (isClosed_le (continuous_const.mul he) hm).inter (isClosed_le hm (continuous_const.mul he))
  have H : Ico 0 S⊆{s | (31/32)*Real.exp (-s)≤ m s ∧ m s≤(32/31)*Real.exp (-s)} := by
    intro s hs
    have hEq : m s=Real.exp (-s+C.degreeGateNormalLog K D e s) := by
      change degreeGateRegularProduct (C.offers e) (degreeGateNormalHit K D e) s=_
      exact degree_gate_regular_product_log _ _ _ (hHit s hs)
    have hL : (31/32:ℝ)≤Real.exp (-(1/32)) := by
      linarith only [Real.add_one_le_exp (-(1/32:ℝ))]
    have hU : Real.exp (1/32:ℝ)≤32/31 := by
      rw [show Real.exp (1/32:ℝ)=(Real.exp (-(1/32)))⁻¹ by rw [Real.exp_neg,inv_inv]]
      exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by norm_num; exact hL)
    have h := abs_le.mp (hLog s hs)
    change (31/32)*Real.exp (-s)≤ m s ∧ m s≤(32/31)*Real.exp (-s)
    rw [hEq,Real.exp_add]
    refine ⟨?_,?_⟩
    · rw [mul_comm (31/32:ℝ)]
      exact mul_le_mul_of_nonneg_left (hL.trans (Real.exp_le_exp.mpr h.1)) (Real.exp_nonneg _)
    · rw [mul_comm (32/31:ℝ)]
      exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr h.2).trans hU) (Real.exp_nonneg _)
  have hFinal := closure_minimal H hb
  rw [closure_Ico hS.ne] at hFinal
  exact hFinal

#print axioms effective_proxy_private_band_closed
end
end JSP960.TrueFourCycle
