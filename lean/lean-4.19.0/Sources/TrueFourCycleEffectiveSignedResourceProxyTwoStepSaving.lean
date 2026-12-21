module

public import TrueFourCycleEffectiveOrderedWalkMatrix
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A simple path is distinct from its endpoint two steps earlier. Thus
discarding all other exclusions may still use the off-diagonal
two-step bound, without including the much larger diagonal. -/
theorem effective_proxy_two_step_saving (A B C : Matrix V V ℝ) (u v : V) {D K : ℝ}
    (hK : 0≤K) (hA : ∀ x,0≤A u x)
    (hD : (∑ x,A u x)≤D) (hBC : ∀ x,x≠v→(B*C) x v≤K) :
    (∑ x,if x≠v then A u x*(B*C) x v else 0)≤D*K := by
  calc
    _ ≤ ∑ x,A u x*K := sum_le_sum fun x _=>by
      split_ifs with hx
      · exact mul_le_mul_of_nonneg_left (hBC x hx) (hA x)
      · exact mul_nonneg (hA x) hK
    _ = (∑ x,A u x)*K := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hD hK

theorem effective_proxy_short_row_power (A : Matrix V V ℝ) {D : ℝ}
    (hD : 0≤D) (hA : ∀ i j,0≤A i j) (hc : ∀ i,(∑ j,A i j)≤D) :
    ∀ k, (∀ i j,0≤(A^k) i j) ∧ (∀ i,(∑ j,(A^k) i j)≤D^k) := by
  intro k
  induction k with
  | zero => simp [Matrix.one_apply]; intro i j; split <;> norm_num
  | succ k ih =>
    simp only [pow_succ,Matrix.mul_apply]
    refine ⟨fun i j=>sum_nonneg fun t _=>mul_nonneg (ih.1 i t) (hA t j),fun i=>?_⟩
    rw [sum_comm]
    simp_rw [←mul_sum]
    refine (sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hc j) (ih.1 i j)).trans ?_
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (ih.2 i) hD

theorem effective_proxy_two_step_power_bound (A : Matrix V V ℝ) {D K : ℝ}
    (hD : 0≤D) (hK : 0≤K) (hA : ∀ i j,0≤A i j) (hc : ∀ i,(∑ j,A i j)≤D)
    (h₂ : ∀ i j,i≠j→(A*A) i j≤K) (u v : V) (k : ℕ) :
    (∑ x,if x≠v then (A^k) u x*(A*A) x v else 0)≤D^k*K :=
  effective_proxy_two_step_saving (A^k) A A u v hK
    ((effective_proxy_short_row_power A hD hA hc k).1 u)
    ((effective_proxy_short_row_power A hD hA hc k).2 u) (fun x hx=>h₂ x v hx)

#print axioms effective_proxy_two_step_power_bound
end
end JSP960.TrueFourCycle
