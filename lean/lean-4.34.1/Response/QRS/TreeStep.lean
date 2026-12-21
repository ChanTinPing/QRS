module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
@[expose] public section

/-!
# Averaging and exact expansion for independent child replicas

For a fixed arity and gate, child-law products can be averaged exactly.
The opened-slot expansion uses only finite distributivity; no derivative,
asymptotic estimate, or fitted compressed response is an input.
-/

namespace Response.QRS.TreeStep

open Finset
variable {ι : Type*} {X : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]

/-- Signed response to child replica laws. The readout can be the indicator
of a specified output word of length k. -/
noncomputable def push (B : (∀ i, X i) → ℝ) (p : ∀ i, X i → ℝ) : ℝ :=
  ∑ x, B x * ∏ i, p i (x i)

/-- An exact finite-report form of averaging over conditionally independent
child records: the product of the child weights is essential. Each
`p i (r i)` is the *joint* replica law for one child record. -/
theorem average_push {R : ι → Type*} [∀ i, Fintype (R i)]
    (B : (∀ i, X i) → ℝ) (w : ∀ i, R i → ℝ)
    (p : ∀ i, R i → X i → ℝ) :
    (∑ r : ∀ i, R i, (∏ i, w i (r i)) * push B (fun i => p i (r i))) =
      push B (fun i x => ∑ s, w i s * p i s x) := by
  unfold push
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.prod_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.prod_mul_distrib,←mul_assoc, mul_comm (∏ i, w i (r i)),mul_assoc]

/-- The term where precisely the listed slots receive their signed
defects, with all other slots frozen to baseline laws. -/
noncomputable def term (B : (∀ i, X i) → ℝ)
    (v d : ∀ i, X i → ℝ) (S : Finset ι) : ℝ :=
  ∑ x, B x * (∏ i ∈ S, d i (x i)) * ∏ i ∈ univ \ S, v i (x i)

theorem expand (B : (∀ i, X i) → ℝ)
    (v d : ∀ i, X i → ℝ) :
    push B (fun i x => d i x + v i x) = ∑ S ∈ univ.powerset, term B v d S := by
  unfold push term
  simp_rw [prod_add,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]


variable {K Y : Type*}

/-- Turning a deterministic gate into a readout on k-replica inputs
takes one indicator for the *whole* target word. -/
noncomputable def wordReadout [Fintype K] [DecidableEq K] [DecidableEq Y]
    (F : (∀ i, X i) → Y) (y : K → Y) (x : ∀ i, K → X i) : ℝ :=
  if (fun t => F (fun i => x i t)) = y then 1 else 0

/-- Exact one-generation recursion at a fixed observed parent gate.
`p i s` are distributions on child replica strings, given a child
report. The baseline `v i` may be the constant-word law of a fully
revealed child with the same prior. No estimate of the terms with
three or more defects is presupposed. -/
theorem one_generation [Fintype K] [DecidableEq K] [DecidableEq Y]
    {R : ι → Type*} [∀ i, Fintype (R i)]
    (F : (∀ i, X i) → Y) (y : K → Y)
    (w : ∀ i, R i → ℝ) (p : ∀ i, R i → (K → X i) → ℝ)
    (v : ∀ i, (K → X i) → ℝ) :
    (∑ r : ∀ i, R i, (∏ i, w i (r i)) * push (wordReadout F y) (fun i => p i (r i))) =
      ∑ S ∈ univ.powerset, term (wordReadout F y) v
        (fun i x => (∑ s, w i s * p i s x) - v i x) S := by
  rw [average_push,←expand]
  congr 1
  funext i x
  exact (sub_add_cancel _ _).symm

end Response.QRS.TreeStep
