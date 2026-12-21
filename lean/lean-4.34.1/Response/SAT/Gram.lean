module

public import Response.SAT.Bridge
public import Response.SAT.Compact
@[expose] public section
open MeasureTheory Real Filter
noncomputable section
namespace Response.SAT
open Observation
variable {μ ν : ChannelLaw}

def gap (μ ν : ChannelLaw) :=
  edge μ ν ν - edge μ ν μ -
    (edge μ μ ν - edge μ μ μ)

theorem gram {ρ : ER.Law} (hi : Interior μ) (hj : Interior ν)
    (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) :
    HasSum (drift μ ν) (gap μ ν) := by
  have hh := ((triple_sum hi ν ν).sub (triple_sum hi ν μ)).sub
    ((triple_sum hi μ ν).sub (triple_sum hi μ μ))
  have he : gap μ ν = adjustedEdge μ ν ν - adjustedEdge μ ν μ -
      (adjustedEdge μ μ ν - adjustedEdge μ μ μ) := by
    unfold gap
    linarith only [correction hi hj hm,correction hi hj hn,correction hi hi hm,correction hi hi hn]
  rw [he]
  apply hh.congr_fun
  intro i
  unfold coeff drift
  ring

theorem star_fixed {ρ : ER.Law} {rate : ℝ} {f : ℝ → ℝ}
    (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) (hi : Interior μ) (hj : Interior ν)
    (hp : 0 < ∫ x, x.val * x.val ∂ρ.toMeasure)
    (hl : 0 < rate) (hf : HasDerivWithinAt f (4*rate*gap μ ν) (Set.Ioi 0) 0)
    (hmax : ∀ x, 0 < x → x ≤ 1 → f x ≤ f 0) : μ = ν :=
  stationary hm hn (fun _ _ => paired_moment hm hp _ _) hl (gram hi hj hm hn) hf hmax
end Response.SAT
#print axioms Response.SAT.star_fixed
