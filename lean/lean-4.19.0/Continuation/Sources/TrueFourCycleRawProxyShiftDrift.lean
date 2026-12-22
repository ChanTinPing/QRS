module

-- Unverified source: finite physical drift row after changing only the gate shifts.
public import TrueFourCycleRawProxyTriadicLoss
@[expose] public section

/-! The first comparison uses the same true shift (signed triadic
bound). This separately pays the difference between true and proxy
shifts by the true acceptance-probability row, keeping its time weight
frozen at the output time. -/
namespace JSP960.TrueFourCycle
open Set Finset
open scoped BigOperators
noncomputable section

theorem raw_proxy_shifted_product_abs {q w : ℝ} (hq : q∈Icc (0:ℝ) 1)
    (hw : w∈Icc (0:ℝ) 1) (x y : Fin 3→ℝ)
    (hx : ∀ i,x i∈Icc (0:ℝ) (2*q+w)) (hy : ∀ i,y i∈Icc (0:ℝ) (2*q+w)) :
    |x 0*x 1*x 2-y 0*y 1*y 2|≤(4*q^2+5*w)*(∑ i,|x i-y i|) := by
  have hEq : x 0*x 1*x 2-y 0*y 1*y 2 =
      (x 0-y 0)*(x 1*x 2)+(x 1-y 1)*(y 0*x 2)+(x 2-y 2)*(y 0*y 1) := by ring
  have h₀ := raw_proxy_reference_pair_bound hq hw (hx 1).1 (hx 2).1 (hx 1).2 (hx 2).2
  have h₁ := raw_proxy_reference_pair_bound hq hw (hy 0).1 (hx 2).1 (hy 0).2 (hx 2).2
  have h₂ := raw_proxy_reference_pair_bound hq hw (hy 0).1 (hy 1).1 (hy 0).2 (hy 1).2
  rw [hEq]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul (x 0-y 0) (x 1*x 2),abs_mul (x 1-y 1) (y 0*x 2),
    abs_mul (x 2-y 2) (y 0*y 1),
    abs_of_nonneg (mul_nonneg (hx 1).1 (hx 2).1),
    abs_of_nonneg (mul_nonneg (hy 0).1 (hx 2).1),
    abs_of_nonneg (mul_nonneg (hy 0).1 (hy 1).1)]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)))
    (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))).trans_eq ?_
  rw [Fin.sum_univ_three]
  ring

theorem raw_proxy_total_gate_shift_drift {T : Type*} [Fintype T]
    (x y : T→Fin 3→ℝ) (w : T→ℝ) (σ : T→Fin 3→Bool) {q : ℝ}
    (hq : q∈Icc (0:ℝ) 1) (hw : ∀ T,w T∈Icc (0:ℝ) 1)
    (hx : ∀ T i,x T i∈Icc (0:ℝ) (2*q+w T))
    (hy : ∀ T i,y T i∈Icc (0:ℝ) (2*q+w T)) :
    (∑ T,-(x T 0*x T 1*x T 2-y T 0*y T 1*y T 2)*
      (triadicSide (σ T 0)+triadicSide (σ T 1)+triadicSide (σ T 2)))≤
      12*q^2*(∑ T,∑ i,|x T i-y T i|)+15*(∑ T,∑ i,w T*|x T i-y T i|) := by
  have hSign (b : Bool) : |triadicSide b|=1 := by cases b <;> norm_num [triadicSide]
  have hPt (T : T) : 
      -(x T 0*x T 1*x T 2-y T 0*y T 1*y T 2)*
        (triadicSide (σ T 0)+triadicSide (σ T 1)+triadicSide (σ T 2)) ≤
      3*((4*q^2+5*w T)*(∑ i,|x T i-y T i|)) := by
    let P := x T 0*x T 1*x T 2-y T 0*y T 1*y T 2
    let C := triadicSide (σ T 0)+triadicSide (σ T 1)+triadicSide (σ T 2)
    have hC : |C|≤3 := by
      unfold C
      refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
      rw [hSign,hSign,hSign]
      norm_num
    change -P*C≤_
    calc
      _ ≤ |-P * C| := le_abs_self _
      _ = |C| * |P| := by rw [abs_mul,abs_neg,mul_comm]
      _ ≤ 3 * |P| := mul_le_mul_of_nonneg_right hC (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (raw_proxy_shifted_product_abs hq (hw T) (x T) (y T) (hx T) (hy T)) (by norm_num)
  refine (Finset.sum_le_sum (fun T _=>hPt T)).trans_eq ?_
  simp only [Finset.mul_sum,Finset.sum_add_distrib,add_mul,mul_add,mul_assoc]
  apply congrArg₂ HAdd.hAdd
  · apply Finset.sum_congr rfl
    intro T _
    apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro T _
    apply Finset.sum_congr rfl
    intro i _
    ring

#print axioms raw_proxy_total_gate_shift_drift
end
end JSP960.TrueFourCycle
