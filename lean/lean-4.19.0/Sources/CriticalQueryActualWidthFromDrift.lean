module

public import CriticalQueryActualScalarReflection
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section

/-!
# Width and root-count bound from the real one-coordinate error budget
The signed offspring drift can use the same old-overlap and host-degree
square bounds as Hellinger. Cauchy-Schwarz converts only their aggregate
square cost into a scalar path bound, not pointwise degree regularity.
-/
namespace JSP960.CriticalQuery.FixedSample.TrueChronology
open Finset FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {P S : Finset V} {K : ℕ}
variable (C : TrueChronology G P S K)

def scalarBatchInnovation (mu : ℕ→ℝ) (i : ℕ) : ℝ :=
  if i∈C.popIndices then ((C.births i).card:ℝ)-mu i else 0

def scalarBatchDifference (mu ref : ℕ→ℝ) (i : ℕ) : ℝ :=
  if i∈C.popIndices then mu i-ref i else 0

def scalarReferenceDrift (ref : ℕ→ℝ) (i : ℕ) : ℝ :=
  if i∈C.popIndices then ref i-1 else 0

theorem actual_queue_from_centered_and_drift (hS : S⊆P) (mu ref : ℕ→ℝ)
    (E A D : ℝ) (hE : 0≤E) (hA : 0≤A) (hD : 0≤D)
    (hM : ∀ i ≤ K,|∑ j∈range i,C.scalarBatchInnovation mu j|≤E)
    (hSqr : ∀ i ≤ K,(∑ j∈range i,(C.scalarBatchDifference mu ref j)^2)≤A)
    (hRef : ∀ i ≤ K,|∑ j∈range i,C.scalarReferenceDrift ref j|≤D) (i : ℕ) (hi : i≤K) :
    C.rootCount i≤E+√((K:ℝ)*A)+D+1 ∧
    C.queueLen i≤2*(E+√((K:ℝ)*A)+D)+1 := by
  have hNon : 0≤E+√((K:ℝ)*A)+D:=by positivity
  apply C.actual_width_and_roots hS _ hNon _ i hi
  intro j hj
  have hB : ∀ t, C.netOffspring t =
      C.scalarBatchInnovation mu t + C.scalarBatchDifference mu ref t + C.scalarReferenceDrift ref t := by
    intro t
    by_cases h : t∈C.popIndices
    · simp only [netOffspring,scalarBatchInnovation,scalarBatchDifference,scalarReferenceDrift,ite_eq_left h]
      ring
    · simp [netOffspring,scalarBatchInnovation,scalarBatchDifference,scalarReferenceDrift,h]
  have hsq := sum_mul_sq_le_sq_mul_sq (range j) (fun _=>(1:ℝ)) (C.scalarBatchDifference mu ref)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hsq
  have hSq : (∑ t∈range j,C.scalarBatchDifference mu ref t)^2≤(K:ℝ)*A :=
    hsq.trans ((mul_le_mul_of_nonneg_left (hSqr j hj) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hA))
  have hAbs := Real.abs_le_sqrt hSq
  simp only [hB,sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (hM j hj) hAbs)) (hRef j hj))

#print axioms actual_queue_from_centered_and_drift
end
end JSP960.CriticalQuery.FixedSample.TrueChronology
