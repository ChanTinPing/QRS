module

public import SATEnergyFixedWindowLayers
@[expose] public section

/-! Conditioning on the public type needs no division by the probability
of a null degree/sign pattern. Both formulae include all null types. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport ReverseReport.Cavity

def tagCount (t : PublicType) (z : Bool) : ℕ :=
  ∑ i, if t.2 i = z then 1 else 0

theorem tagCount_eq (m n : ℕ) :
    tagCount (armTicket m n) true = m ∧ tagCount (armTicket m n) false = n := by
  unfold tagCount armTicket
  simp only [Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right]
  simp

def publicBill {d : ℕ} (t : PublicType) (f : Written d → ℝ≥0∞) :=
  layerBill f (tagCount t true) (tagCount t false)

theorem variable_ticket_test {d : ℕ} (t : PublicType) (f : Written d → ℝ≥0∞) :
    (∑' w, wordRate d false t w * f ⟨t.1,w⟩) =
     typeRate d false t * publicBill t f := by
  have ht : typeRate d false t = ∑' w, wordRate d false t w *
      (fun _ : Written d => (1 : ℝ≥0∞)) ⟨t.1,w⟩ := by simp [typeRate]
  rw [ht,variableByCounts,variableByCounts t (fun _ : Written d => (1 : ℝ≥0∞)),← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro m
  rw [mul_assoc,← ENNReal.tsum_mul_right]
  apply congrArg (fun z => armCost m * z)
  apply tsum_congr
  intro n
  by_cases h : armTicket m n = t
  · subst t
    rw [ite_eq_left rfl,ite_eq_left rfl]
    have h1 : layerBill (fun _ : Written d => (1 : ℝ≥0∞)) m n = 1 := by
      simp [layerBill]
    rw [h1,mul_one,publicBill,(tagCount_eq m n).1,(tagCount_eq m n).2]
  · simp only [h,↓reduceIte,mul_zero,zero_mul]

theorem clause_ticket_test {d : ℕ} (t : PublicType) (f : Written d → ℝ≥0∞) :
    (∑' w, wordRate d true t w * f ⟨t.1,w⟩) =
     typeRate d true t *
       ∫⁻ w,f (actualClauseSignedWord d w) ∂actualClauseSignedWordBase := by
  have : IsProbabilityMeasure actualClauseSignedWordBase := by
    unfold actualClauseSignedWordBase
    infer_instance
  have ht : typeRate d true t = ∑' w, wordRate d true t w *
      (fun _ : Written d => (1 : ℝ≥0∞)) ⟨t.1,w⟩ := by simp [typeRate]
  rw [ht,wordRateClause,wordRateClause t (fun _ : Written d => (1 : ℝ≥0∞))]
  have h (w) : wordTicket true (actualClauseSignedWord d w) = ⟨3,fun _ => false⟩ := rfl
  by_cases he : (⟨3,fun _ => false⟩ : PublicType) = t
  · simp only [atTicket,h,he,↓reduceIte,lintegral_const,measure_univ,mul_one]
  · simp only [atTicket,h,he,↓reduceIte,lintegral_zero,mul_zero,zero_mul]

#print axioms variable_ticket_test
#print axioms clause_ticket_test
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
