module

public import ERPathSides
@[expose] public section

/-! Scale by the joint mass of one incoming history and a blank
letter. Summing the resulting inequalities only needs column totals,
including when some history has zero blank mass. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe PortPool
open scoped Classical Topology

variable {d : ℝ} {k l : ℕ} {A J : Type} [Fintype A] [Fintype J]
    (hd : 0 < d) (π : Stars l A k)
    (rev : A → A) (send : A → Option (Fin k)) (side : A → J)

omit [Fintype J] in
theorem spending_sum (f : J → ℝ) :
    spending hd π rev send side f =
      ∑ a, supply hd π a * liftMass rev send side f a := by
  let c := liftMass rev send side f
  have eq (a : A) : supply hd π a * c a =
      palm hd π (fun _ w => ∑ b, if (w b).tag = a then c a else 0) := by
    rw [mul_comm,supply,← palm_scale]
    simp only [mul_sum,mul_ite,mul_one,mul_zero]
  change _ = ∑ a, supply hd π a * c a
  simp_rw [eq]
  rw [← palm_sum]
  apply congrArg (palm hd π)
  funext j w
  conv_rhs => rw [sum_comm]
  simp [c]

structure Marginals (μ : J → ℝ) (left : A → ℝ) (m : ℝ) : Prop where
  nn : ∀ j, 0 ≤ μ j
  ln : ∀ a, 0 ≤ left a
  range : 0 ≤ m ∧ m ≤ 1
  bound : ∀ a, emptyPort rev send a →
    left a * μ (side a) ≤ supply hd π a ∧ supply hd π a ≤ 2 * (left a * μ (side a))
  sum : ∀ j, (∑ a, if emptyPort rev send a ∧ side a = j then left a else 0) = m

variable {μ : J → ℝ} {left : A → ℝ} {m : ℝ}

theorem Marginals.bounds (law : Marginals hd π rev send side μ left m)
    {f : J → ℝ} (nf : ∀ j, 0 ≤ f j) :
    m * (∑ j, μ j * f j) ≤ spending hd π rev send side f ∧
    spending hd π rev send side f ≤ 2 * (m * (∑ j, μ j * f j)) := by
  let c := liftMass rev send side f
  have eq : m * (∑ j, μ j * f j) = ∑ a, left a * μ (side a) * c a := by
    calc
      _ = ∑ j, ∑ a, (if emptyPort rev send a ∧ side a = j then left a else 0) *
            (μ j * f j) := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by rw [← sum_mul,law.sum]
      _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro a _
          by_cases h : emptyPort rev send a <;> simp [h,c,liftMass,ite_mul,mul_assoc]
  rw [eq,spending_sum,mul_sum]
  constructor
  · apply sum_le_sum
    intro a _
    by_cases h : emptyPort rev send a
    · exact mul_le_mul_of_nonneg_right (law.bound a h).1 (lift_nn _ _ _ nf a)
    simp [c,liftMass,h]
  apply sum_le_sum
  intro a _
  by_cases h : emptyPort rev send a
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (law.bound a h).2 (lift_nn _ _ _ nf a)
  simp [c,liftMass,h]

def chargeRatio (μ f : J → ℝ) (j : J) := f j / μ j

omit [Fintype J] in
theorem Marginals.pay (law : Marginals hd π rev send side μ left m)
    {a : A} (act : emptyPort rev send a) (f : J → ℝ) (nn : ∀ j, 0 ≤ f j)
    (p : ℝ) (bound : p ≤ left a * f (side a)) (zero : supply hd π a = 0 → p ≤ 0) :
    p ≤ supply hd π a * chargeRatio μ f (side a) := by
  rcases (law.nn (side a)).eq_or_lt with hz|pos
  · have eq : supply hd π a = 0 := le_antisymm
      ((law.bound a act).2.trans_eq (by rw [← hz,mul_zero,mul_zero])) (supply_nonneg _ _ _)
    rw [eq,zero_mul]
    exact zero eq
  refine bound.trans ?_
  unfold chargeRatio
  rw [← mul_div_assoc,le_div_iff₀ pos,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (law.bound _ act).1 (nn _)

theorem Marginals.ratio_cost (law : Marginals hd π rev send side μ left m)
    {f : J → ℝ} (nn : ∀ j, 0 ≤ f j) :
    spending hd π rev send side (chargeRatio μ f) ≤ 2 * (m * ∑ j, f j) := by
  refine (law.bounds _ _ _ _ _ (f:=chargeRatio μ f)
    (fun j => div_nonneg (nn j) (law.nn j))).2.trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_le_sum fun j _ => ?_) law.range.1) (by norm_num)
  rcases (law.nn j).eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact nn j
  exact (mul_div_cancel₀ _ h.ne').le

#print axioms Marginals.ratio_cost
end Response.ERLower.Macro
