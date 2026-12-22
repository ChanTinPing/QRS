module

public import CriticalQueryActualJointView
public import CriticalQueryReferenceVetoDependency
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset Reference
noncomputable section
variable {A : Type*} [Fintype A]

def aliveTerminalPotential (alive : A→Prop) [DecidablePred alive]
    (V : List A→ℝ) : (n : ℕ)→List A→Path A n→ℝ
  | 0,h,_ => V h
  | n+1,h,w => if alive w.1 then aliveTerminalPotential alive V n (w.1::h) w.2 else 0

def allAlive (alive : A→Prop) : (n : ℕ)→Path A n→Prop
  | 0,_ => True
  | n+1,w => alive w.1 ∧ allAlive alive n w.2

local instance (alive : A→Prop) (n : ℕ) (w : Path A n) : Decidable (allAlive alive n w) := Classical.propDecidable _

omit [Fintype A] in
theorem aliveTerminalPotential_dominates (alive : A→Prop) [DecidablePred alive]
    (V : List A→ℝ) (hV : ∀ h,1≤V h) (n : ℕ) (h : List A) (w : Path A n) :
    (if allAlive alive n w then (1:ℝ) else 0)≤aliveTerminalPotential alive V n h w := by
  classical
  induction n generalizing h with
  | zero =>
    rw [ite_eq_left (show allAlive alive 0 w from trivial)]
    exact hV h
  | succ n ih =>
    by_cases hz : alive w.1
    · rw [aliveTerminalPotential,ite_eq_left hz]
      simpa only [allAlive, hz, true_and] using ih (w.1::h) w.2
    · rw [aliveTerminalPotential,ite_eq_right hz,ite_eq_right (show ¬ allAlive alive (n+1) w from fun h => hz h.1)]

theorem aliveTerminalPotential_moment_le (K : List A→FiniteLaw A)
    (alive : A→Prop) [DecidablePred alive] (V : List A→ℝ) (θ : ℝ)
    (hStep : ∀ h,Real.exp θ*pathMean (K h) (fun o=>if alive o then V (o::h) else 0)≤V h)
    (n : ℕ) (h : List A) :
    Real.exp (θ*n)*pathMean (pathLaw K h n) (aliveTerminalPotential alive V n h)≤V h := by
  classical
  induction n generalizing h with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,Real.exp_zero,one_mul,pathMean,aliveTerminalPotential,←sum_mul,
      (pathLaw K h 0).total,le_refl]
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,Real.exp_add,pathLaw]
    erw [pathMean_join_exact]
    have hScaled :
        Real.exp (θ*n)*
          (∑ o,(K h).mass o*pathMean (pathLaw K (o::h) n)
            (fun z=>aliveTerminalPotential alive V (n+1) h (o,z)))≤
        pathMean (K h) (fun o=>if alive o then V (o::h) else 0) := by
      rw [mul_sum,pathMean]
      apply sum_le_sum
      intro o _
      by_cases ho : alive o
      · simp only [aliveTerminalPotential,ite_eq_left ho]
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (ih (o::h)) ((K h).nonneg _)
      · simp [aliveTerminalPotential,ho,pathMean]
    rw [mul_comm (Real.exp (θ*n)),mul_assoc]
    exact (mul_le_mul_of_nonneg_left hScaled (Real.exp_nonneg _)).trans (hStep h)

theorem alive_path_exponential_tail (K : List A→FiniteLaw A)
    (alive : A→Prop) [DecidablePred alive] (V : List A→ℝ) (θ : ℝ)
    (hV : ∀ h,1≤V h)
    (hStep : ∀ h,Real.exp θ*pathMean (K h) (fun o=>if alive o then V (o::h) else 0)≤V h)
    (n : ℕ) (h : List A) :
    eventProb (pathLaw K h n) (allAlive alive n)≤V h*Real.exp (-(θ*n)) := by
  classical
  have hM := aliveTerminalPotential_moment_le K alive V θ hStep n h
  have hp : eventProb (pathLaw K h n) (allAlive alive n)≤
      pathMean (pathLaw K h n) (aliveTerminalPotential alive V n h) := by
    unfold eventProb pathMean
    apply sum_le_sum
    intro w _
    have han := mul_le_mul_of_nonneg_left (aliveTerminalPotential_dominates alive V hV n h w)
      ((pathLaw K h n).nonneg w)
    by_cases H : allAlive alive n w <;> simpa [H] using han
  rw [Real.exp_neg,←div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _)).trans hM

end
end JSP960.CriticalQuery.Predictable
