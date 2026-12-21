module

public import Response.SAT.Square
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (Law)
open Observation

theorem cycle_integral (μ ν ξ : ChannelLaw) (g : ℝ → ℝ → ℝ) :
    (∫ p, g (posterior p) (prior p) ∂product μ ν ξ) =
    ∫ p, g (posterior p) (prior p) ∂product ξ μ ν := by
  unfold product
  rw [← (measurePreserving_prodAssoc μ.toMeasure ν.toMeasure ξ.toMeasure).integral_comp'
      (fun p => g (posterior p) (prior p)),
    ← integral_prod_swap (fun p => g (posterior p) (prior p))]
  apply integral_congr_ae
  filter_upwards with p
  change g (p.1.1.2.val*(p.1.2.2.val*p.2.2.val)) (p.1.1.1.val*(p.1.2.1.val*p.2.1.val)) =
    g (p.2.2.val*(p.1.1.2.val*p.1.2.2.val)) (p.2.1.val*(p.1.1.1.val*p.1.2.1.val))
  congr 1 <;> ring

theorem edge_cycle (μ ν ξ : ChannelLaw) :
    edge μ ν ξ = edge ξ μ ν := cycle_integral μ ν ξ raw

def offsetEdge (μ ν ξ : ChannelLaw) := edge μ ν ξ - adjustedEdge μ ν ξ

theorem offset_cycle (μ ν ξ : ChannelLaw) :
    offsetEdge μ ν ξ = offsetEdge ξ μ ν := by
  unfold offsetEdge adjustedEdge
  rw [edge_cycle,cycle_integral μ ν ξ adjusted]

variable {ρ : Law} {μ ν ξ : ChannelLaw}

theorem change_third (hr : Regular ρ) (hm : Calibrated ρ μ) (hn : Calibrated ρ ν)
    {a b : ChannelLaw} (ha : Calibrated ρ a) (hb : Calibrated ρ b) :
    offsetEdge μ ν a = offsetEdge μ ν b :=
  (correction (hm.interior hr) (hn.interior hr) ha).trans
    (correction (hm.interior hr) (hn.interior hr) hb).symm

theorem common_edge (hr : Regular ρ) (hm : Calibrated ρ μ) (hn : Calibrated ρ ν)
    (hξ : Calibrated ρ ξ) {a : ChannelLaw} (ha : Calibrated ρ a) :
    offsetEdge μ ν ξ = offsetEdge a a a := by
  rw [change_third hr hm hn hξ ha,offset_cycle,
    change_third hr ha hm hn ha,offset_cycle,change_third hr ha ha hm ha]

end Response.SAT
