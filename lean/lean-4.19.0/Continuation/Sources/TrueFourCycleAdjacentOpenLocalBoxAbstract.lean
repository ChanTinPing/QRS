module

-- Source only. Isolated deterministic finite core of the local box.
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section

/-- The same live edge support and one forecast give a pointwise Gram
comparison without any whole-matrix norm. Absolute values can be kept
*inside* the fourth-label sum and hence any fixed fourth mask can stay. -/
theorem adjacent_open_local_box_gram_bound {I : Type*} [Fintype I] [DecidableEq I]
    (H : I→Finset I) (X B : I→I→ℝ) (c lam eps : ℝ) (hc : 0≤c) (hLam : 0≤lam)
    (hEps : 0≤eps) (hSym : ∀ i j,i∈H j ↔ j∈H i)
    (hX : ∀ i j,|X i j|≤c+(if j∈H i then lam else 0))
    (hB : ∀ i j,|B i j|≤c+(if j∈H i then lam else 0))
    (hΔ : ∀ i j,|X i j-B i j| ≤ (if j∈H i then eps else 0)) (a b : I) :
    (∑ d,|X a d*X d b-B a d*B d b|) ≤
      eps*(c*((H a).card+(H b).card)+2*lam*(H a∩H b).card) := by
  let A (d : I) : ℝ := if d∈H a then 1 else 0
  let C (d : I) : ℝ := if d∈H b then 1 else 0
  have hA (d : I) : 0≤A d := by unfold A; split <;> norm_num
  have hC (d : I) : 0≤C d := by unfold C; split <;> norm_num
  have hBnd (s : ℝ) (S : Finset I) (d : I) :
      (if d∈S then s else 0)=s*(if d∈S then 1 else 0) := by
    by_cases h : d∈S <;> simp [h]
  have hFlip (s : ℝ) (d : I) :
      (if b∈H d then s else 0)=(if d∈H b then s else 0) :=
    if_congr (hSym b d) rfl rfl
  have hP (d : I) : |X a d*X d b-B a d*B d b| ≤
      (eps*A d)*(c+lam*C d)+(c+lam*A d)*(eps*C d) := by
    have h₁ : |X a d-B a d|≤eps*A d := (hΔ a d).trans_eq (hBnd eps (H a) d)
    have h₂ : |X d b-B d b|≤eps*C d := (hΔ d b).trans_eq ((hFlip eps d).trans (hBnd eps (H b) d))
    have h₃ : |X d b|≤c+lam*C d := (hX d b).trans_eq (congrArg (c+·)
      ((hFlip lam d).trans (hBnd lam (H b) d)))
    have h₄ : |B a d|≤c+lam*A d := (hB a d).trans_eq (congrArg (c+·) (hBnd lam (H a) d))
    rw [show X a d*X d b-B a d*B d b =
        (X a d-B a d)*X d b+B a d*(X d b-B d b) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add
      (mul_le_mul h₁ h₃ (abs_nonneg _) (mul_nonneg hEps (hA d)))
      (mul_le_mul h₄ h₂ (abs_nonneg _) (add_nonneg hc (mul_nonneg hLam (hA d))))
  have hAC (d : I) : A d*C d=(if d∈H a∩H b then (1:ℝ) else 0) := by
    by_cases ha : d∈H a <;> by_cases hb : d∈H b <;>
      simp [A,C,Finset.mem_inter,ha,hb]
  have hP' (d : I) :
      (eps*A d)*(c+lam*C d)+(c+lam*A d)*(eps*C d) =
        eps*c*A d+eps*c*C d+(2*eps*lam)*(if d∈H a∩H b then 1 else 0) := by
    rw [←hAC]
    ring
  have hSum (S : Finset I) : (∑ d : I,if d∈S then (1:ℝ) else 0)=(S.card:ℝ) := by
    rw [←Finset.sum_filter]
    simp
  refine (Finset.sum_le_sum (fun d _=>hP d)).trans_eq ?_
  simp_rw [hP',Finset.sum_add_distrib,←Finset.mul_sum]
  simp only [A,C,hSum]
  ring

#print axioms adjacent_open_local_box_gram_bound
end
end JSP960.TrueFourCycle
