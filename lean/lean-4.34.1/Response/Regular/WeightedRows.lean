module

public import Response.Regular.HardInput
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}
variable {ν : TwoWords C d → ℝ} {H : Labels C → Labels C → ℝ}

/-- This comparison includes every label, even if either coordinate
of the centre is a wildcard. -/
theorem centre_below_port (law : PortLaw ν wordPorts H) (pos : ∀ x, 0 ≤ ν x)
    (hd : 4*(Fintype.card C:ℝ) ≤ ((d+1:ℕ):ℝ)) (a : Labels C) :
    fiber centres ν a ≤ 2*out H a := by
  let n := ((d+1:ℕ):ℝ)
  have k : 0 < n/2 := by unfold n; positivity
  have row (x) : n/2 * (if centres x = a then ν x else 0) ≤ ν x * outputHits a x := by
    split
    next e =>
      rw [mul_comm,← e]
      exact mul_le_mul_of_nonneg_left (output_many x hd) (pos x)
    next =>
      rw [mul_zero]
      exact mul_nonneg (pos x) (Finset.sum_nonneg fun _ _ => by split <;> norm_num)
  have w := Finset.sum_le_sum (s:=Finset.univ) fun x _ => row x
  rw [← Finset.mul_sum,output_sum law] at w
  apply le_of_mul_le_mul_left _ k
  exact w.trans_eq (by unfold n; ring)

variable {B : Type*} [Fintype B]

theorem weighted_actual {r s e : B → ℝ} (loss : ∀ a, s a ≤ 2*r a)
    (n : ∀ a, 0 ≤ e a) :
    (∑ a, s a * e a) ≤ 2 * ∑ a, r a * e a := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => by linarith only [mul_le_mul_of_nonneg_right (loss a) (n a)]

theorem weighted_reference {r s μ e : B → ℝ} (loss : ∀ a, s a ≤ 2*r a)
    (hs : ∀ a, 0 ≤ s a) (hm : ∀ a, 0 < μ a)
    (n : ∀ a, 0 ≤ e a) (cap : ∀ a, e a ≤ 3) :
    (∑ a, (μ a+s a)*e a) ≤ 6*(∑ a, r a * e a) + 6*∑ a, cost (s a) (μ a) := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have l : μ a ≤ 2*s a + 2*cost (s a) (μ a) := by
    nlinarith only [hellinger (hs a) (hm a),sq_sqrt (hs a),sq_sqrt (hm a).le,
      sq_nonneg (2*√(s a)-√(μ a))]
  linarith only [mul_le_mul_of_nonneg_right l (n a),mul_le_mul_of_nonneg_right (loss a) (n a),
    mul_le_mul_of_nonneg_left (cap a) (cost_nonneg (hs a) (hm a))]

end Response.Regular
