module

public import TrueFourCycleEffectiveRelativeCoreFaceWeight
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

variable {E T : Type} [DecidableEq T]

theorem effective_core_old_omitted_cap (C : Catalog (E:=E) (T:=T))
    (K : C(ClockWindow,(E×T)→ℝ)) (h s : ℝ) (e : E) (a : T)
    (hH : ∀ q∈C.offers e,degreeGateNormalHit K h e q s≤1/4)
    (hLog : |C.degreeGateNormalLog K h e s|≤1/2) :
    let t := degreeGateTime h s
    0<C.survive (extendMap K) e t ∧
      0<C.omit (extendMap K) e a t ∧ |C.omit (extendMap K) e a t|≤4*Real.exp (-s) := by
  intro t
  let q := effectiveRowPresentHit C (extendMap K) e a t
  have hq : q≤1/4 := by
    by_cases ha : a∈C.offers e
    · unfold q effectiveRowPresentHit
      rw [ite_eq_left ha]
      exact hH a ha
    · unfold q effectiveRowPresentHit
      rw [ite_eq_right ha]
      norm_num
  have hDen : 0<1-q := by linarith only [hq]
  have hSurv : C.survive (extendMap K) e t=Real.exp (-s+C.degreeGateNormalLog K h e s) := by
    change degreeGateRegularProduct (C.offers e) (degreeGateNormalHit K h e) s=_
    exact degree_gate_regular_product_log _ _ _ (fun b hb=>(hH b hb).trans_lt (by norm_num))
  have hExp : Real.exp (1/2:ℝ)≤2 := by
    have H : (Real.exp (1/2:ℝ))^2=Real.exp 1 := by
      rw [sq,←Real.exp_add,show (1/2:ℝ)+1/2=1 by norm_num]
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos (1/2:ℝ)]
  have hM := (Real.exp_le_exp.mpr ((abs_le.mp hLog).2)).trans hExp
  rw [effective_omitted_slot_quotient C (extendMap K) e a t (by change q<1; linarith only [hq]),
    hSurv,Real.exp_add]
  refine ⟨by positivity,by positivity,?_⟩
  change |Real.exp (-s)*Real.exp (C.degreeGateNormalLog K h e s)/(1-q)|≤_
  rw [abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ hDen).mpr
  calc
    _ ≤ Real.exp (-s)*2 := mul_le_mul_of_nonneg_left hM (Real.exp_nonneg _)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hq (Real.exp_nonneg (-s)),Real.exp_nonneg (-s)]

#print axioms effective_core_old_omitted_cap
end
end JSP960.TrueFourCycle
