module

public import Response.SAT.Fresh
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (Law)
open Observation

theorem slot_meas (μ ν : ChannelLaw) : Measurable (slot μ ν) := by
  have hh : Measurable (fun p : Input × Arms => logCost (fresh p.1 p.2)) := by
    unfold logCost fresh applyVal gate avoid stay mult before after
    fun_prop
  exact (hh.stronglyMeasurable.integral_prod_right' (ν := coupled μ ν)).measurable

variable {ξ μ : ChannelLaw}

theorem slot_edge (hξ : Interior ξ) (hm : Interior μ) (ν : ChannelLaw) :
    Integrable (slot μ ν) ξ.toMeasure ∧ (∫ p, slot μ ν p ∂ξ.toMeasure) = edge ξ μ ν := by
  have hh := (edge_integrable hξ hm ν).1
  have he (p : Triple) : raw (posterior p) (prior p) = logCost (fresh p.1 p.2) := by
    simp only [raw,posterior,prior,fresh,applyVal,gate,avoid,stay,mult,before,after,mul_assoc]
  rw [edge]
  simp only [he,product] at hh ⊢
  exact ⟨hh.integral_prod_left,(integral_prod _ hh).symm⟩
end Response.SAT
