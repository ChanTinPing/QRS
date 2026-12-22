module

public import TrueFourCycleEffectiveRelativeCorePhysicalNumbers
public import TrueFourCycleEffectiveRelativeCoreEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

theorem effective_core_marginal_band_closed {E T : Type} [DecidableEq T]
    (C : Catalog (E:=E) (T:=T)) (K : C(ClockWindow,(E×T)→ℝ)) (e : E) {h R : ℝ} (hR : 0<R)
    (hLog : ∀ s∈Set.Ico 0 R, |C.degreeGateNormalLog K h e s|≤1/2)
    (hS : ∀ s∈Set.Ico 0 R,∀ q∈C.offers e,degreeGateNormalHit K h e q s<1) :
    ∀ s∈Set.Icc 0 R,Real.exp (-s)/2≤C.survive (extendMap K) e (degreeGateTime h s) ∧
      C.survive (extendMap K) e (degreeGateTime h s)≤2*Real.exp (-s) := by
  let m := fun s=>C.survive (extendMap K) e (degreeGateTime h s)
  have hCont : Continuous m := by
    have ht : Continuous (degreeGateTime h) := by unfold degreeGateTime; fun_prop
    have hm : Continuous (C.survive (extendMap K) e) := by
      unfold Catalog.survive
      exact continuous_finsetProd _ (fun q _=>continuous_const.sub (continuous_extendMap K e q))
    exact hm.comp ht
  have hB (s : ℝ) (hs : s∈Set.Ico 0 R) : Real.exp (-s)/2≤ m s ∧ m s≤2*Real.exp (-s) := by
    have hEq : m s=Real.exp (-s+C.degreeGateNormalLog K h e s) := by
      change degreeGateRegularProduct (C.offers e) (degreeGateNormalHit K h e) s=_
      exact degree_gate_regular_product_log _ _ _ (hS s hs)
    have hExp : Real.exp (1/2:ℝ)≤2 := by
      have H : (Real.exp (1/2:ℝ))^2=Real.exp 1 := by
        rw [sq,←Real.exp_add,show (1/2:ℝ)+1/2=1 by norm_num]
      nlinarith [Real.exp_one_lt_d9,Real.exp_pos (1/2:ℝ)]
    have hLo : (1/2:ℝ)≤Real.exp (C.degreeGateNormalLog K h e s) := by
      calc
        (1/2:ℝ) ≤ Real.exp (-(1/2:ℝ)) := by
          rw [Real.exp_neg,←one_div]
          apply (le_div_iff₀ (Real.exp_pos (1/2:ℝ))).mpr
          linarith only [hExp]
        _ ≤ _ := Real.exp_le_exp.mpr (abs_le.mp (hLog s hs)).1
    have hHi := (Real.exp_le_exp.mpr (abs_le.mp (hLog s hs)).2).trans hExp
    rw [hEq,Real.exp_add]
    exact ⟨(mul_le_mul_of_nonneg_left hLo (Real.exp_nonneg _)).trans_eq' (by ring),
      (mul_le_mul_of_nonneg_left hHi (Real.exp_nonneg _)).trans_eq (mul_comm _ _)⟩
  have hCut : IsClosed {s | Real.exp (-s)/2≤ m s ∧ m s≤2*Real.exp (-s)} := by
    have he : Continuous (fun s : ℝ=>Real.exp (-s)) := Real.continuous_exp.comp continuous_neg
    exact (isClosed_le (he.div_const 2) hCont).inter (isClosed_le hCont (continuous_const.mul he))
  have hT : closure (Set.Ico 0 R) ⊆ {s | Real.exp (-s)/2≤m s ∧ m s≤2*Real.exp (-s)} :=
    closure_minimal (by intro s hs; exact hB s hs) hCut
  rw [closure_Ico hR.ne] at hT
  exact hT

#print axioms effective_core_marginal_band_closed
end
end JSP960.TrueFourCycle
