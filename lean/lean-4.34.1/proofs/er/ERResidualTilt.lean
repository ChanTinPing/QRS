module

public import ERResidualVisible
@[expose] public section

/-! A change of prior that only depends on the emitted record
multiplies the record weight and keeps the hidden posterior.
The identity is homogeneous, including an empty event. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

open Response.ER.Pins

variable {O W : Type} [Fintype O] [Fintype W]
  (J K : Probe.Law (O × W)) (c : ℝ) (d : O → ℝ)

theorem tilt_read
    (change : ∀ f : O × W → ℝ, c * avg K f = avg J (fun a => d a.1 * f a))
    (f : O → Probe.Law W → ℝ) :
    c * avg (observeJoint K) (fun o => f o (hiddenAfter K o)) =
      avg (observeJoint J) (fun o => d o * f o (hiddenAfter J o)) := by
  have weight (o : O) (w : W) : c * K.w (o,w) = J.w (o,w) * d o := by
    simpa [avg, mul_ite] using
      change (fun a => if a = (o,w) then 1 else 0)
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro o _
  dsimp only
  have row (w : W) : c * (observeJoint K).w o * (hiddenAfter K o).w w =
      (observeJoint J).w o * d o * (hiddenAfter J o).w w := by
    rw [mul_assoc,ownJoint_weight,weight,mul_right_comm,ownJoint_weight]
  have marginal : c * (observeJoint K).w o = (observeJoint J).w o * d o := by
    simpa only [← mul_sum,Probe.Law.total,mul_one] using Finset.sum_congr (s₁:=univ)
      rfl (fun w _ => row w)
  rw [← mul_assoc,← mul_assoc,marginal]
  by_cases hz : (observeJoint J).w o * d o = 0
  · rw [hz,zero_mul,zero_mul]
  have same : hiddenAfter K o = hiddenAfter J o := by
    apply law_weights
    intro w
    exact mul_left_cancel₀ hz (by simpa only [marginal] using row w)
  rw [same]

#print axioms tilt_read
end Response.ERLower.Macro
