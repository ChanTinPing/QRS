module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.Observation

def logCost (L : ℝ) := L * log L

theorem log_split (L B : ℝ) :
    logCost (L * B) = logCost L * B + L * logCost B := by
  by_cases hl : L = 0
  · simp [hl,logCost]
  by_cases hb : B = 0
  · simp [hb,logCost]
  unfold logCost
  rw [log_mul hl hb]
  ring

variable {X : Type} [MeasurableSpace X] {B : X → ℝ}

theorem insert_one {P : Measure X} (L : ℝ)
    (hb : Integrable B P) (hc : Integrable (fun x => logCost (B x)) P) :
    (∫ x, logCost (L * B x) ∂P) =
      logCost L * (∫ x, B x ∂P) + L * ∫ x, logCost (B x) ∂P := by
  simp only [log_split]
  rw [integral_add (hb.const_mul _) (hc.const_mul _),integral_const_mul,integral_const_mul]

theorem insert_diff [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] (L : ℝ) (hb : Continuous B)
    (h : (∫ x, B x ∂P) = ∫ x, B x ∂Q) :
    (∫ x, logCost (L * B x) ∂P) - (∫ x, logCost (L * B x) ∂Q) =
      L * ((∫ x, logCost (B x) ∂P) - (∫ x, logCost (B x) ∂Q)) := by
  have hh : Continuous (fun x => logCost (B x)) := continuous_mul_log.comp hb
  have ha (R : Measure X) [IsFiniteMeasure R] :=
    insert_one (P := R) L
      (hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [ha P,ha Q,h,mul_sub,add_sub_add_left_eq_sub]
end Response.Observation
