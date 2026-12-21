module

public import SATEnergyPhysicalCharges
public import SATEnergyFixedWindowNormalize
public import SATEnergyFixedWindowVBlock
@[expose] public section

/-! The inwards pulses at a variable can be read as one finite bit
table. Their true law is exactly a filtered product, not an ansatz. -/
noncomputable section
open scoped Classical Topology ENNReal ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER WindowTrace.FixedBank.Palm
set_option maxHeartbeats 650000

theorem true_grouped :
    ∀ᵐ p ∂wholeBareLaw,Measure.map (decodeActualClauseReports p) (halfFullKernel p) =
    ProbabilityTheory.cond (Measure.pi (rawOneClauseHistory p)) {r | groupedLegal p r} := by
  filter_upwards [actualHalf_cond_selected,decodeActualChildren_assembled_ae] with p hp hA
  rw [← groupPhysicalChild_raw,cond_map_to_report _ (groupPhysicalChild_measurable p)
    (groupedLegal_measurable p),groupPhysicalChild_legal_preimage,hp,
    Measure.map_map (decodeActualClauseReports_measurable p) (assembledHalf_measurable p)]
  apply Measure.map_congr
  filter_upwards [(cond_absolutelyContinuous (μ:=rawChildHistories p)
    (s:=keptChildHistories p)).ae_le hA] with r hr
  exact congrArg (groupPhysicalChild p) hr

def allowed {p : WholeHalf} (b : VBits p) :=
  (∀ j : Fin (actualArm p true).1,b ⟨true,j⟩=false) ∨
    (∀ j : Fin (actualArm p false).1,b ⟨false,j⟩=false)

theorem true_pulse :
    ∀ᵐ p ∂wholeBareLaw, ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ b : VBits p,
      (halfFullKernel p) (pulses p ⁻¹' {b}) = c *
        (if allowed b then ∏ j,rawOneClauseHistory p j (clauseBitEvent (b j)) else 0) := by
  filter_upwards [true_grouped] with p hp
  let μ := Measure.pi (rawOneClauseHistory p)
  let S := {r | groupedLegal p r}
  have hx : μ S ≠ 0 := by
    intro h
    have H := congrArg (fun M => M Set.univ) hp
    change (Measure.map (decodeActualClauseReports p) (halfFullKernel p)) Set.univ =
      (ProbabilityTheory.cond μ S) Set.univ at H
    rw [Measure.map_apply (decodeActualClauseReports_measurable p) MeasurableSet.univ,
      Set.preimage_univ,measure_univ,ProbabilityTheory.cond,_root_.smul_apply,smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,h,mul_zero] at H
    exact one_ne_zero H
  refine ⟨(μ S)⁻¹, ENNReal.inv_ne_top.mpr hx,fun b => ?_⟩
  let T := groupedWarningBits p ⁻¹' {b}
  have hT : MeasurableSet T := (measurableSet_singleton _).preimage (groupedWarningBits_measurable p)
  change (halfFullKernel p) (decodeActualClauseReports p ⁻¹' T) = _
  rw [←Measure.map_apply (decodeActualClauseReports_measurable p) hT,hp,
    ProbabilityTheory.cond,_root_.smul_apply,smul_eq_mul,Measure.restrict_apply hT]
  congr 1
  change μ (T ∩ S) = _
  have hh (r) (hr : r ∈ T) : r ∈ S ↔ allowed b := by
    change allowed (groupedWarningBits p r) ↔ _
    rw [show groupedWarningBits p r = b from hr]
  split
  next h =>
    rw [Set.inter_eq_left.mpr (fun r hr => (hh r hr).mpr h)]
    rw [show T = _ from groupedWarningBits_fibre p b]
    exact Measure.pi_pi _ _
  next h =>
    rw [Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr
      (fun r hr hs => h ((hh r hr).mp hs))),measure_empty]

#print axioms true_pulse
end Response.SATModel.ReverseReport.Cavity
