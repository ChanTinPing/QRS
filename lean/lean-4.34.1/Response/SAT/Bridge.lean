module

public import Response.SAT.Dom
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open Observation

def edge (μ ν ξ : ChannelLaw) :=
  ∫ p, raw (posterior p) (prior p) ∂product μ ν ξ

theorem correction {ρ : ER.Law} {μ ν ξ : ChannelLaw}
    (hm : Interior μ) (hn : Interior ν) (hξ : Calibrated ρ ξ) :
    edge μ ν ξ - adjustedEdge μ ν ξ =
      ∫ p : Input, ∫ q : Input, ∫ x : ER.UnitInterval, change (p.2.val*q.2.val*x.val) (p.1.val*q.1.val*x.val)
        ∂ρ.toMeasure ∂ν.toMeasure ∂μ.toMeasure := by
  obtain ⟨hr,ha⟩ := edge_integrable hm hn ξ
  have hi : Integrable (fun a => raw (posterior a) (prior a) - adjusted (posterior a) (prior a)) (product μ ν ξ) := hr.sub ha
  rw [edge,adjustedEdge,← integral_sub hr ha]
  unfold product at *
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hm.1,hi.prod_right_ae] with p hp hpp
  rw [integral_prod _ hpp]
  apply integral_congr_ae
  filter_upwards with q
  have hu : p.1.val*q.1.val ∈ Set.Ico (0:ℝ) 1 :=
    ⟨mul_nonneg p.1.property.1 q.1.property.1,
      (mul_le_of_le_one_right p.1.property.1 q.1.property.2).trans_lt hp⟩
  have he := affine hξ (p.2.val*q.2.val) hu
  simpa only [change,posterior,prior,← mul_assoc] using he
end Response.SAT
