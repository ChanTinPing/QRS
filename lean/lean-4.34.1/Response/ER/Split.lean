module

public import Response.ER.Flow
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
variable {I : Type}

def evolve (t : ℝ) (A : R) := Real.exp (-t) • NormedSpace.exp A

theorem evolve_add (s t : ℝ) {A B : R} (hc : Commute A B) :
    evolve (s+t) (A+B) = evolve s A * evolve t B := by
  let _ : NormedAlgebra ℚ R := .restrictScalars ℚ ℝ _
  unfold evolve
  rw [NormedSpace.exp_add_of_commute hc,neg_add,Real.exp_add,
    smul_mul_assoc,mul_smul_comm,smul_smul]

def together (s : Finset I) (t : I → ℝ) (A : I → R) :=
  evolve (∑ i ∈ s, t i) (∑ i ∈ s, t i • A i)

omit [CompleteSpace R] in
theorem together_empty (t : I → ℝ) (A : I → R) : together ∅ t A = 1 := by
  simp [together,evolve]

theorem together_insert [DecidableEq I] {s : Finset I} {i : I} (hi : i ∉ s)
    (t : I → ℝ) (A : I → R) (hc : ∀ j ∈ s, Commute (A i) (A j)) :
    together (insert i s) t A = flow (t i) (A i) * together s t A := by
  unfold together
  rw [sum_insert hi,sum_insert hi,evolve_add]
  · rfl
  exact Commute.sum_right _ _ _ fun j hj => ((hc j hj).smul_left _).smul_right _

theorem together_add (s : Finset I) (t : I → ℝ) (A : I → R)
    {B : R} (b : ℝ) (hc : ∀ j ∈ s, Commute B (A j)) :
    evolve (b + ∑ i ∈ s, t i) (b • B + ∑ i ∈ s, t i • A i) =
      flow b B * together s t A := by
  rw [evolve_add]
  · rfl
  exact Commute.sum_right _ _ _ fun j hj => ((hc j hj).smul_left _).smul_right _

theorem flow_of_eigen {V : Type} {k : ℕ} (A : Action V k) (f : Obs V k) {x : ℝ}
    (h : A f = x • f) (t : ℝ) : flow t A f = exp (t*(x-1)) • f := by
  have hn (n : ℕ) : (A^n) f = x^n • f := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,map_smul,h,smul_smul,pow_succ]
  apply BoundedContinuousFunction.ext
  intro E
  change flow t A f E = exp (t*(x-1)) * f E
  apply (flow_apply _ _ _ _).unique
  apply ((poisson_pgf t x).mul_right (f E)).congr_fun
  intro n
  rw [hn,_root_.smul_apply,smul_eq_mul,mul_assoc]

end Response.ER
