module

public import Response.SAT.GCollect
public import Response.SAT.GWeave
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open Green (amount samples Scene draw)
open Reflection
open ER (Law)
variable {ρ : Law} {ν A : ChannelLaw}

def physical (o : Bool) (z : Scene Batch) := amount o (mark z).1 (mark z).2

def charge (o : Bool) (A N : ChannelLaw) :=
  ∫ z, (∫ r, amount o z r ∂samples) ∂draw (coupled A A) N N

theorem physical_meas (o : Bool) : Measurable (physical o) := by
  apply (amount_meas o).comp
  unfold mark pairWith avoid stay
  fun_prop

theorem physical_law {σ : Law} (ha : Calibrated σ A) (hs : safe σ)
    (hr : Regular ρ) (hn : Calibrated ρ ν) (o : Bool) :
    let M := End.full ρ
    Integrable (physical o) (draw (gather ν A) M M) ∧
    (∫ z, physical o z ∂draw (gather ν A) M M) = charge o A (hit M ν) := by
  let M := End.full ρ
  have hm := End.full_cal ρ
  have hh := mark_law ν A M
  have hi := pay_int o ha (hm.push hm avoid_cont avoid_affine)
    (hm.push hn avoid_cont avoid_affine) hs hr.avoid_safe (Green.full_warning ρ)
  change Integrable (Function.uncurry (amount o)) ((draw (coupled A A) (hit M ν) (hit M ν)).prod samples) at hi
  have he := hi
  rw [← hh.map_eq] at he
  refine ⟨he.comp_measurable hh.measurable,?_⟩
  have : IsFiniteMeasure samples := by unfold samples; infer_instance
  have : IsFiniteMeasure (draw (coupled A A) (hit M ν) (hit M ν)) := by
    unfold draw coupled; infer_instance
  have hm' := integral_map (μ := draw (gather ν A) M M) hh.measurable.aemeasurable (amount_meas o).aestronglyMeasurable
  rw [hh.map_eq,integral_prod _ hi] at hm'
  exact hm'.symm

end Response.SAT.Frame