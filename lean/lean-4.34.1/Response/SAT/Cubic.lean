module

public import Response.SAT.Cycle
public import Mathlib.Analysis.Normed.Group.FunctionSeries
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (UnitInterval Law)
open Observation
variable {ρ : Law} {μ ν ξ η : ChannelLaw}

theorem first_linear (hr : Regular ρ) (hm : Calibrated ρ μ) (hn : Calibrated ρ ν)
    (ha : Calibrated ρ ξ) (hb : Calibrated ρ η) (t : UnitInterval) :
    edge (mix μ ν t) ξ η = (1-t.val)*edge μ ξ η + t.val*edge ν ξ η := by
  have hh := hm.mix hn t
  have hs : adjustedEdge (mix μ ν t) ξ η =
      (1-t.val)*adjustedEdge μ ξ η + t.val*adjustedEdge ν ξ η := by
    apply (triple_sum (hh.interior hr) ξ η).unique
    apply (((triple_sum (hm.interior hr) ξ η).mul_left (1-t.val)).add
      ((triple_sum (hn.interior hr) ξ η).mul_left t.val)).congr_fun
    intro i
    unfold mixed
    rw [mix_integral μ ν t (mono_cont _ _)]
    ring
  have hx := common_edge hr hh ha hb hm
  have hy := common_edge hr hm ha hb hm
  have hz := common_edge hr hn ha hb hm
  unfold offsetEdge at hx hy hz
  linear_combination hx - (1-t.val)*hy - t.val*hz + hs

theorem third_linear (hr : Regular ρ) (hm : Calibrated ρ μ) (hn : Calibrated ρ ν)
    (ha : Calibrated ρ ξ) (hb : Calibrated ρ η) (t : UnitInterval) :
    edge ξ η (mix μ ν t) = (1-t.val)*edge ξ η μ + t.val*edge ξ η ν := by
  rw [edge_cycle,first_linear hr hm hn ha hb,edge_cycle ξ η μ,edge_cycle ξ η ν]

theorem edge_path (hr : Regular ρ) (hm : Calibrated ρ μ) (hn : Calibrated ρ ν)
    (t : UnitInterval) :
    edge (mix μ ν t) (mix μ ν t) (mix μ ν t) =
      (1-t.val)^3 * edge μ μ μ + 3*t.val*(1-t.val)^2*edge μ μ ν +
      3*(1-t.val)*t.val^2*edge μ ν ν + t.val^3*edge ν ν ν := by
  have hv := hm.mix hn t
  rw [first_linear hr hm hn hv hv, third_linear hr hm hn hm hv,
    third_linear hr hm hn hn hv]
  have mid {a b : ChannelLaw} (ha : Calibrated ρ a) (hb : Calibrated ρ b) :
      edge a (mix μ ν t) b = (1-t.val)*edge b a μ + t.val*edge b a ν := by
    rw [edge_cycle,third_linear hr hm hn hb ha]
  rw [mid hm hm,mid hm hn,mid hn hm,mid hn hn,
      edge_cycle ν μ μ,edge_cycle μ ν μ,edge_cycle ν μ ν,edge_cycle ν ν μ]
  ring

theorem edge_right (hr : Regular ρ) (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) :
    HasDerivWithinAt (fun t => edge (along μ ν t) (along μ ν t) (along μ ν t))
      (3*(edge μ μ ν - edge μ μ μ)) (Set.Ioi 0) 0 := by
  let f := fun t : ℝ => (1-t)^3 * edge μ μ μ + 3*t*(1-t)^2*edge μ μ ν +
      3*(1-t)*t^2*edge μ ν ν + t^3*edge ν ν ν
  have he (v : ℝ) (hv : v ∈ segment) :
      edge (along μ ν v) (along μ ν v) (along μ ν v) = f v := by
    rw [along_eq μ ν hv]; exact edge_path hr hm hn ⟨v,hv⟩
  have h := hasDerivAt_id' (0:ℝ)
  have k := h.const_sub (1:ℝ)
  have hx : HasDerivAt f (3*(edge μ μ ν - edge μ μ μ)) 0 := by
    convert (((((k.pow 3).mul_const (edge μ μ μ)).add
      (((h.const_mul 3).mul (k.pow 2)).mul_const (edge μ μ ν))).add
      (((k.const_mul 3).mul (h.pow 2)).mul_const (edge μ ν ν))).add
      ((h.pow 3).mul_const (edge ν ν ν))) using 1
    norm_num
    ring
  apply (hx.hasDerivWithinAt.congr he (he 0 (by simp [segment]))).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
    with v h1 h2
  exact ⟨le_of_lt h1,le_of_lt h2⟩
end Response.SAT
#print axioms Response.SAT.edge_right
