module

public import TrueFourCycleEffectiveNonautonomousDyson
@[expose] public section

/-! The effective path clocks are clipped at the handoff endpoints.
Exact ordered opening only needs derivatives in the open physical
window; no artificial differentiability at the seams is imposed. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped BigOperators
noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem ordered_link_dyson_congrOn (right : Bool) (a S : ℝ) (F f g : ℝ → A)
    (hEq : EqOn f g (Icc a S)) (k : ℕ) :
    EqOn (orderedLinkDyson right a F f k) (orderedLinkDyson right a F g k) (Icc a S) := by
  induction k with
  | zero => exact hEq
  | succ k ih =>
    intro u hu
    change orderedLinkVolterra right a F _ u = orderedLinkVolterra right a F _ u
    unfold orderedLinkVolterra
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hu.1] at hv
    dsimp only
    rw [ih ⟨hv.1,hv.2.trans hu.2⟩]

theorem ordered_link_finite_tail_on_window (right : Bool) (a S : ℝ) (F E f : ℝ → A)
    (hF : Continuous F) (hE : Continuous E) (hf : Continuous f)
    (hEq : ∀ t ∈ Icc a S, E t = f t+orderedLinkVolterra right a F E t)
    (k : ℕ) :
    ∀ t ∈ Icc a S,
      E t = (∑ j ∈ Finset.range k, orderedLinkDyson right a F f j t) +
        orderedLinkDyson right a F E k t := by
  have ht (j : ℕ) (t : ℝ) (hu : t ∈ Icc a S) :
      orderedLinkDyson right a F E j t =
        orderedLinkDyson right a F f j t + orderedLinkDyson right a F E (j+1) t := by
    let g := fun s => f s + orderedLinkVolterra right a F E s
    have h := ordered_link_dyson_congrOn right a S F E g hEq j hu
    dsimp only [g] at h
    rw [orderedLinkDyson_add right a F _ _ hF hf
      (orderedLinkVolterra_continuous right a F E hF hE),orderedLinkDyson_step] at h
    exact h
  induction k with
  | zero => simp [orderedLinkDyson]
  | succ k ih =>
    intro t hu
    rw [ih t hu,Finset.sum_range_succ,add_assoc]
    exact congrArg (_+ ·) (ht k t hu)

variable [CompleteSpace A]

theorem ordered_link_exact_finite_tail_from_interior_derivative
    (right : Bool) (a S : ℝ) (F E : ℝ → A)
    (hF : Continuous F) (hE : Continuous E)
    (hDeriv : ∀ u ∈ Ioo a S,
      HasDerivAt E (if right then -(E u*F u) else -(F u*E u)) u)
    (k : ℕ) (t : ℝ) (ht : t ∈ Icc a S) :
    E t = (∑ j ∈ Finset.range k, orderedLinkDyson right a F (fun _ => E a) j t) +
      orderedLinkDyson right a F E k t := by
  apply ordered_link_finite_tail_on_window right a S F E _ hF hE continuous_const _ k t ht
  intro q hq
  have hC : Continuous (fun u => if right then -(E u*F u) else -(F u*E u)) := by
    cases right
    · simp only [Bool.false_eq_true,ite_false]
      change Continuous (-(F * E))
      exact (hF.mul hE).neg
    · simp only [ite_true]
      change Continuous (-(E * F))
      exact (hE.mul hF).neg
  unfold orderedLinkVolterra
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq.1 hE.continuousOn
    (fun v hv => hDeriv v ⟨hv.1,hv.2.trans_le hq.2⟩) (hC.intervalIntegrable a q)]
  abel

end
end JSP960.TrueFourCycle
