module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section

open Finset Real
noncomputable section
namespace Response.Regular
variable {V E : Type} [DecidableEq V]

def endpointCount (l r : E → V) (s : Finset E) (v : V) :=
  (s.filter fun e => l e = v).card + (s.filter fun e => r e = v).card

theorem endpoint_product (l : E → V) {s : Finset E} {u : Finset V} (z : V → ℝ)
    (h : ∀ e ∈ s, l e ∈ u) :
    (∏ e ∈ s, z (l e)) = ∏ v ∈ u, z v ^ (s.filter fun e => l e = v).card := by
  rw [← prod_fiberwise_of_maps_to h]
  refine prod_congr rfl fun v _ => ?_
  rw [← prod_const]
  exact prod_congr rfl fun e he => congrArg z (mem_filter.mp he).2

theorem endpoint_mark_product (l r : E → V) {s : Finset E} {u : Finset V} {y : V → ℝ}
    (hl : ∀ e ∈ s, l e ∈ u) (hr : ∀ e ∈ s, r e ∈ u)
    (hy : ∀ v ∈ u, 1 ≤ y v) (deg : ∀ v ∈ u, 2 ≤ endpointCount l r s v) :
    (∏ v ∈ u, y v) ≤ ∏ e ∈ s, √(y (l e)) * √(y (r e)) := by
  rw [prod_mul_distrib, endpoint_product l (fun v => √(y v)) hl,
    endpoint_product r (fun v => √(y v)) hr, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun v hv => zero_le_one.trans (hy v hv)) fun v hv => ?_
  rw [← pow_add]
  have h : 1 ≤ √(y v) := by simpa using Real.sqrt_le_sqrt (hy v hv)
  exact (Real.sq_sqrt (zero_le_one.trans (hy v hv))).symm.trans_le
    (pow_le_pow_right₀ h (deg v hv))

theorem endpoint_sum (l : E → V) {s : Finset E} {u : Finset V} (z : V → ℝ)
    (h : ∀ e ∈ s, l e ∈ u) :
    (∑ e ∈ s, z (l e)) = ∑ v ∈ u, ((s.filter fun e => l e = v).card : ℝ) * z v := by
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun v _ => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun e he => congrArg z (mem_filter.mp he).2

end Response.Regular
