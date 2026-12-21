module

public import Response.SAT.Place
public import Response.SAT.PaintProd
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Green
open Reflection Observation
variable {ρ σ : ER.Law} {A M N : ChannelLaw}

def load (i : Bool) (z : Scene State) := deltaPair (fun w => bill (gate i w)) z

theorem signal (i : Bool) (ha : Calibrated ρ A) (hm : Calibrated σ M)
    (hn : Calibrated σ N) (hr : safe ρ) (hs : safe σ)
    (hb : ∀ᵐ p ∂M.toMeasure, End.bit p.2.val) :
    Integrable (load i) (draw (coupled A A) N N) ∧
    (∫ z, load i z ∂draw (coupled A A) N N) =
      (seriesFee (leftArm i A M M) (rightArm i A M) -
        seriesFee (leftArm i A N M) (rightArm i A N)) -
      (seriesFee (leftArm i A M N) (rightArm i A M) -
        seriesFee (leftArm i A N N) (rightArm i A N)) := by
  obtain ⟨hl,he⟩ := split_twice (coupled A A) hm hn hb (gate_meas i)
    (gate_int i ha hm hm hr hs) (gate_int i ha hn hm hr hs)
    (gate_int i ha hm hn hr hs) (gate_int i ha hn hn hr hs)
  unfold draw at he
  simp only [gate_sum] at he
  exact ⟨hl,he⟩

theorem joint (d : ℝ) (ha : Calibrated ρ A) (hm : Calibrated σ M)
    (hn : Calibrated σ N) (hr : safe ρ) (hs : safe σ)
    (hb : ∀ᵐ p ∂M.toMeasure, End.bit p.2.val) :
    secondMark d M N A = 2*d^2*((∫ z, load true z ∂draw (coupled A A) N N) +
      (∫ z, load false z ∂draw (coupled A A) N N)) := by
  have he (U V : ChannelLaw) (hu : Calibrated σ U) (hv : Calibrated σ V) :
      seriesFee A (merge (merge A U) V) = seriesFee (merge A (merge U V)) A := by
    rw [merge_assoc]
    exact series_sym (ha.safe hr) (merge_safe ha (hu.push hv mult_cont mult_affine) hr
      (hs.mult_push hs))
  rw [(signal true ha hm hn hr hs hb).2,(signal false ha hm hn hr hs hb).2]
  simp only [leftArm,rightArm,ite_true,Bool.false_eq_true,ite_false,secondMark,rate,
    he _ _ hm hm,he _ _ hm hn,he _ _ hn hm,he _ _ hn hn]
  ring
end Response.SAT.Green
#print axioms Response.SAT.Green.joint
