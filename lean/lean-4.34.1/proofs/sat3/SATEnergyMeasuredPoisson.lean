module

public import Response.SATModel.Clock
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
@[expose] public section

/-!
# Genuine marked-slot decomposition of a Poisson child list

The child report law can be continuous and include the whole prior
mark/assignment history. Only the original generation of the ordered
list is an iid finite product. A tagged slot is removed before evaluating
the test; no independence after selecting a successful relay is used.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open MeasureTheory Finset Response.SATModel

variable {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]

def piReport (n : ℕ) : Measure (Fin n → A) := Measure.pi (fun _ => ν)

instance (n : ℕ) : IsProbabilityMeasure (piReport ν n) := by
  unfold piReport
  infer_instance

theorem real_integral_slot_remove {k : ℕ} (i : Fin (k+1))
    (f : A × (Fin k → A) → ℝ) :
    (∫ a, f (a i,Fin.removeNth i a) ∂piReport ν (k+1)) =
      ∫ p, f p ∂ν.prod (piReport ν k) := by
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => ν) i).integral_comp' f

theorem real_integral_slot_integrable {k : ℕ} (i : Fin (k+1))
    (f : A × (Fin k → A) → ℝ) (hf : Integrable f (ν.prod (piReport ν k))) :
    Integrable (fun a => f (a i,Fin.removeNth i a)) (piReport ν (k+1)) := by
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => ν) i).integrable_comp_of_integrable hf

def markedMeasuredMean (f : ∀ k, A × (Fin k → A) → ℝ) (k : ℕ) :=
  ∫ p, f k p ∂ν.prod (piReport ν k)

def totalMeasuredMark (f : ∀ k, A × (Fin k → A) → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => ∫ a, ∑ i : Fin (k+1), f k (a i,Fin.removeNth i a) ∂piReport ν (k+1)

theorem totalMeasuredMark_succ (f : ∀ k, A × (Fin k → A) → ℝ)
    (k : ℕ) (hf : Integrable (f k) (ν.prod (piReport ν k))) :
    totalMeasuredMark ν f (k+1) = (↑(k+1 : ℕ) : ℝ) * markedMeasuredMean ν f k := by
  change (∫ a, ∑ i : Fin (k+1), f k (a i,Fin.removeNth i a) ∂piReport ν (k+1)) = _
  rw [integral_finsetSum _ (fun i _ => real_integral_slot_integrable ν i (f k) hf)]
  simp_rw [real_integral_slot_remove ν]
  simp only [markedMeasuredMean,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem poisson_real_mark (f : ∀ k, A × (Fin k → A) → ℝ) (rate : ℝ)
    (hf : ∀ k, Integrable (f k) (ν.prod (piReport ν k))) {b : ℝ}
    (hb : HasSum (fun k => poissonWeight rate k * markedMeasuredMean ν f k) b) :
    HasSum (fun k => poissonWeight rate k * totalMeasuredMark ν f k) (rate*b) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,totalMeasuredMark,mul_zero,sub_zero]
  refine (hb.mul_left rate).congr_fun ?_
  intro k
  change poissonWeight rate (k+1) * totalMeasuredMark ν f (k+1) =
    rate * (poissonWeight rate k * markedMeasuredMean ν f k)
  rw [totalMeasuredMark_succ ν f k (hf k), ← mul_assoc, poisson_succ, mul_assoc]

#print axioms real_integral_slot_remove
#print axioms totalMeasuredMark_succ
#print axioms poisson_real_mark
end Response.SATModel.EnergyBridge
