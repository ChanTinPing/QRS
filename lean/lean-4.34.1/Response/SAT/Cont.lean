module

public import Response.SAT.Cycle
public import Response.SAT.Path
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (UnitInterval Law)
open Observation
variable {ρ : Law} {μ : ChannelLaw} {d : ℝ}

def edgeCap (ρ : Law) (i : Index) := coeff i.1 * ∫ x, x.val^i.2 ∂ρ.toMeasure

theorem edge_major (hr : Regular ρ) :
    HasSum (edgeCap ρ) (∫ x, (1-x.val)⁻¹ ∂ρ.toMeasure) := by
  have ha : ∀ᵐ x ∂ρ.toMeasure, (1:ℝ) ∈ Set.Icc (0:ℝ) 1 ∧
      0 ≤ x.val ∧ x.val ≤ x.val ∧ x.val < 1 := by
    filter_upwards [hr.1] with x hx
    exact ⟨by simp,x.property.1,le_rfl,hx⟩
  have he := integrated (z := fun _ => 1) (u := fun x => x.val) measurable_const
    measurable_subtypeVal ha hr.2
  simpa only [point,one_pow,mul_one,integral_const_mul,
    adjusted,logCost,sub_self,zero_mul,zero_add,one_div] using! he

def edgeTerm (i : Index) (μ : ChannelLaw) :=
  let m := mixed μ (i.1+2) i.2
  coeff i.1 * (m * (m * m))

theorem edge_bound (h : Calibrated ρ μ) (i : Index) :
    ‖edgeTerm i μ‖ ≤ edgeCap ρ i := by
  let m := mixed μ (i.1+2) i.2
  have hm : 0 ≤ m := integral_nonneg fun p =>
    mul_nonneg (pow_nonneg p.2.property.1 _) (pow_nonneg p.1.property.1 _)
  have hg : Continuous (fun x : UnitInterval => x.val^i.2) := by fun_prop
  have hb : m ≤ ∫ x, x.val^i.2 ∂ρ.toMeasure := by
    rw [← (h _ hg).1]
    apply integral_mono (compact_int (mono_cont _ _)) (compact_int
      (show Continuous (fun p : Input => p.1.val^i.2) by fun_prop))
    intro p
    exact mul_le_of_le_one_left (pow_nonneg p.1.property.1 _)
      (pow_le_one₀ p.2.property.1 p.2.property.2)
  have hu : m ≤ 1 := hb.trans ((integral_mono (compact_int hg)
    (integrable_const (1:ℝ)) (fun p => pow_le_one₀ p.property.1 p.property.2)).trans (by simp))
  have hc : 0 ≤ coeff i.1 := by unfold coeff; positivity
  change ‖coeff i.1 * (m * (m * m))‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right hm ((mul_le_of_le_one_right hm hu).trans hu)).trans hb) hc

theorem score_cont (hd : 0 ≤ d) (hr : Regular ρ) (hm : Calibrated ρ μ) :
    ContinuousOn (score d) {ν | Calibrated ρ ν} := by
  have hc (i : Index) : Continuous (edgeTerm i) := by
    unfold edgeTerm
    exact continuous_const.mul ((mixed_cont _ _).mul ((mixed_cont _ _).mul (mixed_cont _ _)))
  have ht := continuousOn_tsum (s := {ν | Calibrated ρ ν}) (f := edgeTerm)
    (fun i => (hc i).continuousOn) (edge_major hr).summable (fun i ν hν => edge_bound hν i)
  have he : ContinuousOn (fun ν => edge ν ν ν) {ν | Calibrated ρ ν} := by
    apply ((continuousOn_const (c := offsetEdge μ μ μ)).add ht).congr
    intro ν hν
    have h : Calibrated ρ ν := hν
    have hs : HasSum (fun i => edgeTerm i ν) (adjustedEdge ν ν ν) := triple_sum (h.interior hr) ν ν
    simp only [Pi.add_apply]
    rw [hs.tsum_eq,← common_edge hr h h h hm,offsetEdge,sub_add_cancel]
  exact (site_cont hd hr).sub (continuousOn_const.mul he)
end Response.SAT
#print axioms Response.SAT.score_cont
