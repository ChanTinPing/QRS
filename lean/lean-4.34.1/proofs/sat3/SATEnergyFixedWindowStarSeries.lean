module

public import SATEnergyFixedWindowStarBasis
@[expose] public section

/-! Disintegrate the real Palm integral over ordered pairs of counts.
Both Poisson sums are absolutely convergent. -/
noncomputable section
open scoped Classical Topology ENNReal ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER WindowTrace.FixedBank.Palm
set_option maxHeartbeats 650000
set_option Elab.async false

variable {m n d : ℕ} {Γ : SignedReports d}


theorem pairStar_m (m n : ℕ) : Measurable (pairStar (m:=m) (n:=n)) :=
  (measurable_sigma_mk_of m).prodMap (measurable_sigma_mk_of n)

def floorRow (m : ℕ) : Measure WholeStar :=
  Measure.sum fun n => armCost n • (pairLaw m n).map pairStar

theorem rows_law : wholeStarLaw = Measure.sum fun m => armCost m • floorRow m := by
  ext S hS
  have h := star_layers (measurable_const.indicator hS :
    Measurable (S.indicator (fun _=>(1:ℝ≥0∞))))
  rw [lintegral_indicator hS,setLIntegral_one] at h
  rw [h,Measure.sum_apply _ hS]
  refine tsum_congr fun m=>?_
  rw [_root_.smul_apply,smul_eq_mul,floorRow,Measure.sum_apply _ hS]
  refine congrArg (armCost m * ·) (tsum_congr fun n=>?_)
  rw [_root_.smul_apply,smul_eq_mul,Measure.map_apply (pairStar_m m n) hS,
    ←setLIntegral_one,←lintegral_indicator (hS.preimage (pairStar_m m n))]
  rfl

theorem armSmall (m : ℕ) : armCost m ≠ ∞ := ENNReal.ofReal_ne_top
theorem armKeep (m : ℕ) : armCost m ≠ 0 := (arm_pos m).ne'

theorem sum_rows {f : WholeStar → ℝ} (hf : Measurable f) (hi : Integrable f wholeStarLaw) :
    (∀ m n, Integrable (fun x=>f (pairStar x)) (pairLaw m n)) ∧
    (∀ m, Summable (fun n => (armCost n).toReal * ∫ x,f (pairStar x) ∂pairLaw m n)) ∧
    HasSum (fun m=> (armCost m).toReal * ∑' n, (armCost n).toReal * ∫ x,f (pairStar x) ∂pairLaw m n)
      (∫ p,f p ∂wholeStarLaw) := by
  rw [rows_law] at hi ⊢
  have hj (m : ℕ) : Integrable f (floorRow m) :=
    (integrable_smul_measure (armKeep m) (armSmall m)).mp
      (hi.mono_measure (Measure.le_sum (fun k=>armCost k • floorRow k) m))
  have hm (m : ℕ) : HasSum
      (fun n => (armCost n).toReal * ∫ x,f (pairStar x) ∂pairLaw m n) (∫ p,f p ∂floorRow m) := by
    have hl := hasSum_integral_measure (show Integrable f
      (Measure.sum fun n=>armCost n • (pairLaw m n).map pairStar) from hj m)
    simp only [integral_smul_measure,smul_eq_mul,
      integral_map (pairStar_m m _).aemeasurable hf.aestronglyMeasurable] at hl
    exact hl
  refine ⟨fun m n=>?_,fun m=>(hm m).summable,?_⟩
  · apply (integrable_map_measure hf.aestronglyMeasurable (pairStar_m m n).aemeasurable).mp
    exact (integrable_smul_measure (armKeep n) (armSmall n)).mp ((hj m).mono_measure
      (Measure.le_sum (fun k=>armCost k • (pairLaw m k).map pairStar) n))
  · have hl := hasSum_integral_measure hi
    simp only [integral_smul_measure,smul_eq_mul] at hl
    simp_rw [fun m=>(hm m).tsum_eq]
    exact hl

#print axioms sum_rows
end Response.SATModel.ReverseReport.Cavity
end
