module

public import SATMidStable
public import SATMidSecant
@[expose] public section

/-! Scalar cost of one application of the conjugated operator. -/

noncomputable section
namespace Response.SATSign.Middle
open MeasureTheory
open SAT
open Finset
open scoped RealInnerProductSpace
attribute [local instance] arm_prob

def both (f : Bool → Place → ℝ) (u : Input) :=
  f true (readArms u) + f false (readArms u)

def tariff (j : ℕ) (H : Param → ℝ) (p : Param) (e : Bool) (q : Place) :=
  slope e q p ^ j * H (move e q p)

namespace Mix

variable {n : ℕ} (m : Mix n)

def bill (f : Fin n → Input → ℝ) :=
  gain * ∑ i, m.w i * ∫ u, f i u ∂nullPriorArms

def payment (z : Space) (r : Place) (e : Bool) (q : Place) :=
  amount e q r * m.eval z (shifted e q r)

theorem payment_eq (z : Space) (r : Place) (e : Bool) (q : Place) :
    m.payment z r e q = ⟪m.half.act z,turned e q r⟫ := by
  rw [payment,eval_eq,turned,real_inner_smul_right]

theorem payment_int (z : Space) (r : Place) :
    Integrable (both (m.payment z r)) nullPriorArms := by
  unfold both
  simp only [payment_eq]
  exact ((innerSL ℝ (m.half.act z)).integrable_comp (turned_int true r)).add
    ((innerSL ℝ (m.half.act z)).integrable_comp (turned_int false r))

theorem payment_sum (z : Space) (r : Place) :
    ⟪m.half.act z,operator (atom r)⟫ =
      ∫ u, both (m.payment z r) u ∂nullPriorArms := by
  rw [operator_atom,inner_add_right,averaged_inner,averaged_inner]
  simp only [both,payment_eq]
  exact (integral_add ((innerSL ℝ (m.half.act z)).integrable_comp (turned_int true r))
    ((innerSL ℝ (m.half.act z)).integrable_comp (turned_int false r))).symm

theorem eval_step (z : Space) (r : Place) :
    m.eval (m.step z) r =
      m.bill (fun i => both (m.payment z (damp (m.site i) r))) := by
  rw [eval,step_apply,real_inner_smul_left,m.half.symm,half_double]
  have he : ⟪operator (m.half.act z),m.full.act (atom r)⟫ =
      ⟪m.half.act z,operator (m.full.act (atom r))⟫ := operator_symm.isSymmetric _ _
  rw [he,full_atom,map_sum,inner_sum,bill]
  simp only [map_smul,real_inner_smul_right,payment_sum]

theorem eval_bound (z : Space) (r : Place) (f : Fin n → Input → ℝ)
    (hi : ∀ i, Integrable (f i) nullPriorArms)
    (hh : ∀ i u, |both (m.payment z (damp (m.site i) r)) u| ≤ f i u) :
    |m.eval (m.step z) r| ≤ m.bill f := by
  rw [eval_step,bill,bill,abs_mul,abs_of_pos gain_pos]
  apply mul_le_mul_of_nonneg_left _ gain_pos.le
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (m.nonneg i),← Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (m.nonneg i)
  apply (norm_integral_le_integral_norm _).trans
  exact integral_mono (m.payment_int z _).norm (hi i) fun u => by
    rw [Real.norm_eq_abs]
    exact hh i u

def rateCard (j : ℕ) (H : Param → ℝ) (p : Param) (i : Fin n) (u : Input) :=
  (m.site i).val^(j-2) * both (tariff j H (shrink (m.site i) p)) u

structure Schur (m : Mix n) (j : ℕ) (H : Param → ℝ) : Prop where
  large : ∀ p, 1 ≤ H p
  int : ∀ p i, Integrable (m.rateCard j H p i) nullPriorArms
  le : ∀ p, m.bill (m.rateCard j H p) ≤ H p

theorem bill_mul {f : Fin n → Input → ℝ} (a : ℝ) :
    m.bill (fun i u => a*f i u) = a*m.bill f := by
  simp only [bill,integral_const_mul]
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem bill_add {f g : Fin n → Input → ℝ}
    (hf : ∀ i, Integrable (f i) nullPriorArms) (hg : ∀ i, Integrable (g i) nullPriorArms) :
    m.bill (fun i u => f i u+g i u) = m.bill f + m.bill g := by
  simp only [bill,integral_add (hf _) (hg _),mul_add,Finset.sum_add_distrib]

end Mix
end Response.SATSign.Middle
