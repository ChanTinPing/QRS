module

public import Response.SAT.Triple
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open Observation

def raw (z u : ℝ) := logCost ((1-z)/(1-u))
def change (z u : ℝ) := raw z u - adjusted z u
def offset (u : ℝ) := -log (1-u)/(1-u)
def linearPart (u : ℝ) := (log (1-u)-1)/(1-u)

theorem change_eq {z u : ℝ} (hu : u < 1) : change z u = offset u + z * linearPart u := by
  have hh := (sub_pos.mpr hu).ne'
  by_cases h : 1-z = 0
  · have hz : z = 1 := by linarith
    subst z
    unfold change raw adjusted logCost offset linearPart
    simp only [sub_self,zero_div,zero_mul]
    ring
  unfold change raw adjusted logCost offset linearPart
  rw [log_div h hh]
  ring

theorem affine {ρ : ER.Law} {μ : ChannelLaw} (h : Calibrated ρ μ)
    (z : ℝ) {u : ℝ} (hu : u ∈ Set.Ico (0:ℝ) 1) :
    (∫ q, change (z*q.2.val) (u*q.1.val) ∂μ.toMeasure) =
    ∫ x, change (z*x.val) (u*x.val) ∂ρ.toMeasure := by
  have hx (x : ER.UnitInterval) : u*x.val < 1 :=
    (mul_le_of_le_one_right hu.1 x.property.2).trans_lt hu.2
  have hn (x : ER.UnitInterval) := (sub_pos.mpr (hx x)).ne'
  let f (x : ER.UnitInterval) := offset (u*x.val)
  let g (x : ER.UnitInterval) := z * linearPart (u*x.val)
  have hf : Continuous f := by unfold f offset; fun_prop (disch := exact hn _)
  have hg : Continuous g := by unfold g linearPart; fun_prop (disch := exact hn _)
  have he (x y : ER.UnitInterval) : change (z*y.val) (u*x.val) = f x + y.val*g x := by
    rw [change_eq (hx x)]
    unfold g f
    ring
  have hi {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
      [CompactSpace X] {P : Measure X} [IsFiniteMeasure P] {v : X → ℝ} (hv : Continuous v) :
      Integrable v P := hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [he]
  have h1 : Integrable (fun q : Input => f q.1) μ.toMeasure := hi (by fun_prop)
  have h2 : Integrable (fun q : Input => q.2.val * g q.1) μ.toMeasure := hi (by fun_prop)
  have h3 : Integrable (fun x : ER.UnitInterval => x.val * g x) ρ.toMeasure := hi (by fun_prop)
  rw [integral_add h1 h2,integral_add (hi hf) h3,(h f hf).1,(h g hg).2]
end Response.SAT
