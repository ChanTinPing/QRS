module

public import TrueFourCyclePrefixSourceSectorBridge
@[expose] public section

/-! Exact signed density-change polynomial. The coefficient inputs
are signed path/square sums, not an unsigned C4 Lipschitz bound. -/
namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity.SameM
open scoped BigOperators Classical
noncomputable section

def offCenterC3 (a b c d : ℝ) := a*b*c+a*b*d+a*c*d+b*c*d
def offCenterC2 (a b c d : ℝ) := a*b+a*c+a*d+b*c+b*d+c*d
def offCenterC1 (a b c d : ℝ) := a+b+c+d

def offCenterCoef3 {n : ℕ} (B : Fin n → Fin n → ℝ) : ℝ :=
  cycleFold (fun a b c d=>offCenterC3 (B a b) (B b c) (B c d) (B d a))

def offCenterCoef2 {n : ℕ} (B : Fin n → Fin n → ℝ) : ℝ :=
  cycleFold (fun a b c d=>offCenterC2 (B a b) (B b c) (B c d) (B d a))

def offCenterCoef1 {n : ℕ} (B : Fin n → Fin n → ℝ) : ℝ :=
  cycleFold (fun a b c d=>offCenterC1 (B a b) (B b c) (B c d) (B d a))

def offCenterCoef0 (n : ℕ) : ℝ :=
  cycleFold (fun (_ _ _ _ : Fin n)=> (1:ℝ))

theorem off_center_polynomial {n : ℕ} (B : Fin n → Fin n → ℝ) (h : ℝ) :
    cycleFold (cycleWeight (fun a b=>B a b-h)) - cycleFold (cycleWeight B) =
      (-h)*offCenterCoef3 B+h^2*offCenterCoef2 B+
        (-(h^3))*offCenterCoef1 B+h^4*offCenterCoef0 n := by
  have hF (a b c d : Fin n) :
      (if distinctCycle a b c d then cycleWeight (fun a b=>B a b-h) a b c d else 0)-
        (if distinctCycle a b c d then cycleWeight B a b c d else 0) =
      (-h)*(if distinctCycle a b c d then offCenterC3 (B a b) (B b c) (B c d) (B d a) else 0)+
      h^2*(if distinctCycle a b c d then offCenterC2 (B a b) (B b c) (B c d) (B d a) else 0)+
      (-(h^3))*(if distinctCycle a b c d then offCenterC1 (B a b) (B b c) (B c d) (B d a) else 0)+
      h^4*(if distinctCycle a b c d then (1:ℝ) else 0) := by
    by_cases hD : distinctCycle a b c d
    · simp only [if_pos hD,cycleWeight,offCenterC3,offCenterC2,offCenterC1]
      ring
    · simp [hD]
  unfold offCenterCoef3 offCenterCoef2 offCenterCoef1 offCenterCoef0 cycleFold
  simp only [←sum_sub_distrib, hF, sum_add_distrib, ←mul_sum]

theorem off_center_taylor_bound {n : ℕ} (B : Fin n → Fin n → ℝ) (h : ℝ)
    {C3 C2 C1 C0 : ℝ} (h3 : |offCenterCoef3 B|≤C3)
    (h2 : |offCenterCoef2 B|≤C2) (h1 : |offCenterCoef1 B|≤C1)
    (h0 : |offCenterCoef0 n|≤C0) :
    |cycleFold (cycleWeight (fun a b=>B a b-h))-cycleFold (cycleWeight B)|≤
      |h| * C3+|h|^2*C2+|h|^3*C1+|h|^4*C0 := by
  rw [off_center_polynomial]
  let X := (-h)*offCenterCoef3 B
  let Y := h^2*offCenterCoef2 B
  let Z := (-(h^3))*offCenterCoef1 B
  let W := h^4*offCenterCoef0 n
  have hSum : |X+Y+Z+W| ≤ |X|+|Y|+|Z|+|W| :=
    (abs_add_le _ _).trans (add_le_add_right
      ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)) _)
  refine hSum.trans ?_
  simp only [X,Y,Z,W,abs_mul,abs_neg,abs_pow]
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h3 (abs_nonneg h))
    (mul_le_mul_of_nonneg_left h2 (pow_nonneg (abs_nonneg h) _)))
    (mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg h) _)))
    (mul_le_mul_of_nonneg_left h0 (pow_nonneg (abs_nonneg h) _))

/-- The only nonzero repeat intersection for a zero-diagonal
three-path is a=c and b=d. This is pointwise before summing. -/
theorem off_center_triple_repeat_identity {n : ℕ} (B : Fin n → Fin n → ℝ)
    (hd : ∀ x, B x x=0) (a b c d : Fin n) :
    let z := B a b*B b c*B c d
    (if distinctCycle a b c d then z else 0) =
      z-(if a=c then z else 0)-(if b=d then z else 0)-
        (if a=d then z else 0)+(if a=c ∧ b=d then z else 0) := by
  intro z
  by_cases hp : a=b
  · have hz : z=0 := by simp [z,hp,hd]
    simp [hz]
  by_cases hq : b=c
  · have hz : z=0 := by simp [z,hq,hd]
    simp [hz]
  by_cases hr : c=d
  · have hz : z=0 := by simp [z,hr,hd]
    simp [hz]
  by_cases h₃ : a=d
  · have h₁ : a ≠ c := fun h => hr (h.symm.trans h₃)
    have h₂ : b ≠ d := fun h => hp (h₃.trans h.symm)
    simp [distinctCycle,h₁,h₂,h₃,hp,hr,Ne.symm hr,Ne.symm hp]
  by_cases h₁ : a=c <;> by_cases h₂ : b=d <;>
    simp only [distinctCycle,hp,hq,hr,h₁,h₂,h₃,ne_eq,not_true_eq_false,not_false_eq_true,
      and_true,true_and,false_and,and_false,if_true,if_false] <;> ring

theorem off_center_triple_fold_expansion {n : ℕ} (B : Fin n → Fin n → ℝ)
    (hd : ∀ x, B x x=0) :
    let s := fun a b c d=>B a b*B b c*B c d
    cycleFold s =
      (∑ a,∑ b,∑ c,∑ d,s a b c d) -
      (∑ a,∑ b,∑ c,∑ d,if a=c then s a b c d else 0) -
      (∑ a,∑ b,∑ c,∑ d,if b=d then s a b c d else 0) -
      (∑ a,∑ b,∑ c,∑ d,if a=d then s a b c d else 0) +
      (∑ a,∑ b,∑ c,∑ d,if a=c ∧ b=d then s a b c d else 0) := by
  intro s
  unfold cycleFold
  simp only [s,off_center_triple_repeat_identity B hd, sum_sub_distrib,sum_add_distrib]

#print axioms off_center_triple_fold_expansion
#print axioms off_center_taylor_bound
end
end JSP960.TrueFourCycle
