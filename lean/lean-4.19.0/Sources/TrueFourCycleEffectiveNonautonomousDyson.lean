module

public import TrueFourCycleEffectiveDissipation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

/-! Exact time-dependent ordered opening of the effective link
propagator. The two orientations have genuinely different products;
reversing a noncommuting family without switching its multiplication
side would not produce the right-hand mixed column. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped BigOperators Interval
noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def orderedLinkVolterra (right : Bool) (a : ℝ) (F f : ℝ → A) (t : ℝ) : A :=
  ∫ s in a..t, if right then -(f s*F s) else -(F s*f s)

omit [CompleteSpace A] in
theorem orderedLinkVolterra_continuous (right : Bool) (a : ℝ) (F f : ℝ → A)
    (hF : Continuous F) (hf : Continuous f) : Continuous (orderedLinkVolterra right a F f) := by
  cases right
  · exact intervalIntegral.continuous_primitive (fun u v => ((hF.mul hf).neg).intervalIntegrable u v) a
  · exact intervalIntegral.continuous_primitive (fun u v => ((hf.mul hF).neg).intervalIntegrable u v) a

omit [CompleteSpace A] in
theorem orderedLinkVolterra_add (right : Bool) (a : ℝ) (F f g : ℝ → A)
    (hF : Continuous F) (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    orderedLinkVolterra right a F (fun s => f s+g s) t =
      orderedLinkVolterra right a F f t + orderedLinkVolterra right a F g t := by
  cases right
  · simp only [orderedLinkVolterra,Bool.false_eq_true,ite_false,mul_add,neg_add]
    exact intervalIntegral.integral_add ((hF.mul hf).neg.intervalIntegrable a t)
      ((hF.mul hg).neg.intervalIntegrable a t)
  · simp only [orderedLinkVolterra,ite_true,add_mul,neg_add]
    exact intervalIntegral.integral_add ((hf.mul hF).neg.intervalIntegrable a t)
      ((hg.mul hF).neg.intervalIntegrable a t)

def orderedLinkDyson (right : Bool) (a : ℝ) (F f : ℝ → A) : ℕ → ℝ → A
  | 0 => f
  | k+1 => orderedLinkVolterra right a F (orderedLinkDyson right a F f k)

omit [CompleteSpace A] in
theorem orderedLinkDyson_continuous (right : Bool) (a : ℝ) (F f : ℝ → A)
    (hF : Continuous F) (hf : Continuous f) (k : ℕ) :
    Continuous (orderedLinkDyson right a F f k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact orderedLinkVolterra_continuous right a F _ hF ih

omit [CompleteSpace A] in
theorem orderedLinkDyson_add (right : Bool) (a : ℝ) (F f g : ℝ → A)
    (hF : Continuous F) (hf : Continuous f) (hg : Continuous g) (k : ℕ) :
    orderedLinkDyson right a F (fun x => f x+g x) k =
      fun x => orderedLinkDyson right a F f k x + orderedLinkDyson right a F g k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext t
    simp only [orderedLinkDyson,ih]
    exact orderedLinkVolterra_add right a F _ _ hF
      (orderedLinkDyson_continuous right a F f hF hf k)
      (orderedLinkDyson_continuous right a F g hF hg k) t

omit [CompleteSpace A] in
theorem orderedLinkDyson_step (right : Bool) (a : ℝ) (F f : ℝ → A) (k : ℕ) :
    orderedLinkDyson right a F (orderedLinkVolterra right a F f) k =
      orderedLinkDyson right a F f (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [orderedLinkDyson,ih]

omit [CompleteSpace A] in
theorem ordered_link_exact_finite_tail (right : Bool) (a : ℝ) (F E f : ℝ → A)
    (hF : Continuous F) (hE : Continuous E) (hf : Continuous f)
    (hEq : ∀ t, E t = f t+orderedLinkVolterra right a F E t)
    (k : ℕ) (t : ℝ) :
    E t = (∑ j ∈ Finset.range k, orderedLinkDyson right a F f j t) +
      orderedLinkDyson right a F E k t := by
  have h₀ : E = (fun u => f u+orderedLinkVolterra right a F E u) := funext hEq
  have ht (j : ℕ) : orderedLinkDyson right a F E j t =
      orderedLinkDyson right a F f j t + orderedLinkDyson right a F E (j+1) t := by
    have h := congrFun (congrArg (fun g => orderedLinkDyson right a F g j) h₀) t
    rw [orderedLinkDyson_add right a F _ _ hF hf
      (orderedLinkVolterra_continuous right a F E hF hE),orderedLinkDyson_step] at h
    exact h
  induction k with
  | zero => simp [orderedLinkDyson]
  | succ k ih =>
    rw [ih,Finset.sum_range_succ,add_assoc]
    exact congrArg (_+ ·) (ht k)

theorem ordered_link_exact_finite_tail_from_derivative
    (right : Bool) (a : ℝ) (F E : ℝ → A)
    (hF : Continuous F) (hE : Continuous E)
    (hDeriv : ∀ u, HasDerivAt E (if right then -(E u*F u) else -(F u*E u)) u)
    (k : ℕ) (t : ℝ) :
    E t = (∑ j ∈ Finset.range k, orderedLinkDyson right a F (fun _ => E a) j t) +
      orderedLinkDyson right a F E k t := by
  apply ordered_link_exact_finite_tail right a F E _ hF hE continuous_const _
  intro q
  have hC : Continuous (fun u => if right then -(E u*F u) else -(F u*E u)) := by
    cases right
    · simp only [Bool.false_eq_true,ite_false]
      change Continuous (-(F * E))
      exact (hF.mul hE).neg
    · simp only [ite_true]
      change Continuous (-(E * F))
      exact (hE.mul hF).neg
  unfold orderedLinkVolterra
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hDeriv u)
    (hC.intervalIntegrable a q)]
  abel

end
end JSP960.TrueFourCycle
