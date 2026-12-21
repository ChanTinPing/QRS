module

public import Response.SATGraph.WeakGarden
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section

/-! After reindexing a packet as independent owner blocks, the joint
charge is the sum of owner charges. No assumption of strict positivity
is needed: a single null word can annihilate the entire density.
For a punctured request the other owners integrate to one. -/
noncomputable section
open scoped Classical
open Finset MeasureTheory Response.SATGraph
namespace Response.SATModel.ReverseReport

variable {I : Type} [Fintype I]

theorem cash_product (y : I → ℝ) :
    cash (∏ i, y i) = ∑ i, ∏ j, (if i=j then cash (y j) else y j) := by
  have hf (i : I) :
      (∏ j, (if i=j then cash (y j) else y j)) = (∏ j,y j) * Real.log (y i) := by
    calc
      _ = ∏ j,y j * (if i=j then Real.log (y i) else 1) := by
        apply prod_congr rfl
        intro j _
        split
        · subst j
          rfl
        · simp
      _ = _ := by rw [prod_mul_distrib]; simp
  simp_rw [hf]
  rw [← mul_sum,cash]
  by_cases h : ∀ i ∈ univ, y i ≠ 0
  · rw [Real.log_prod h]
  · push Not at h
    obtain ⟨i,hi,h0⟩ := h
    rw [prod_eq_zero hi h0,zero_mul,zero_mul]

variable {X : I → Type} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (z : ∀ i,X i → ℝ)

theorem single_owner_read (hn : ∀ i,(∫ x,z i x ∂μ i)=1)
    (i : I) (r : ∀ j, X j → ℝ) :
    (∫ x : (j:I) → X j, ∏ j, (if i=j then r j (x j) else z j (x j)) ∂Measure.pi μ) =
      ∫ x,r i x ∂μ i := by
  rw [integral_fintype_prod_eq_prod (fun j x => if i=j then r j x else z j x),
    prod_eq_single i]
  · simp
  · intro j _ h
    simpa only [ite_eq_right (Ne.symm h)] using hn j
  · simp

theorem owner_cash_sum (hz : ∀ i, Integrable (z i) (μ i))
    (hc : ∀ i, Integrable (fun x => cash (z i x)) (μ i))
    (hn : ∀ i,(∫ x,z i x ∂μ i)=1) :
    (∫ x : (j:I) → X j,cash (∏ j,z j (x j)) ∂Measure.pi μ) =
      ∑ i, ∫ x,cash (z i x) ∂μ i := by
  simp_rw [cash_product]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun i _ => single_owner_read μ z hn i (fun j x=>cash (z j x))
  · intro i _
    refine Integrable.fintype_prod_dep (f:=fun j x=> if i=j then cash (z j x) else z j x) ?_
    intro j
    by_cases h : i=j
    · simpa only [ite_eq_left h] using hc j
    · simpa only [ite_eq_right h] using hz j

#print axioms owner_cash_sum
#print axioms single_owner_read
end Response.SATModel.ReverseReport
