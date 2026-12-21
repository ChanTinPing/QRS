module

public import ZigzagTransMonomials
@[expose] public section

/-! A ratio inequality that cancels the entire cost of candidates
unaffected by forcing. Only a chosen sublist in the numerator is
needed, and the numerator itself may vanish. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
variable {X I : Type} [DecidableEq X] {B : Finset X} {o : X → ℝ}
  {s u : I → Finset X} {A T R : Finset I}

def fullCharge (B : Finset X) (o : X → ℝ) (s : I → Finset X) (A : Finset I) :=
  ∑ i ∈ A, (cubeMarginal B o s i + 2*(cubeMarginal B o s i)^2)

def saving (B : Finset X) (o : X → ℝ) (s : I → Finset X) (T R : Finset I) :=
  ∑ i ∈ R, (cubeMarginal B o s i - damage B o s T i)

def charge (B : Finset X) (o : X → ℝ) (s : I → Finset X) (T A R : Finset I) :=
  saving B o s (R ∪ (T \ A)) R

theorem comparison (hn : ∀ x, 0 ≤ o x) (sub : ∀ i, u i ⊆ B)
    (ha : A ⊆ T) (hr : R ⊆ A)
    (same : ∀ i ∈ T, i ∉ A → s i = u i)
    (small : ∀ i ∈ A, cubeMarginal B o s i ≤ 1/2) :
    surv B o u T ≤ surv B o s T *
      exp (fullCharge B o s A - charge B o u T A R) := by
  let D := T \ A
  have h : surv B o s D = surv B o u D := by
    apply oddsProbability_congr
    intro S _
    exact ⟨fun i j h => by rw [← same _ (mem_sdiff.mp h).1 (mem_sdiff.mp h).2]; exact i j h,
      fun i j h => by rw [same _ (mem_sdiff.mp h).1 (mem_sdiff.mp h).2]; exact i j h⟩
  have l : surv B o u D * exp (-(fullCharge B o s A)) ≤ surv B o s T := by
    rw [← h]
    have e : A ∪ D = T := union_sdiff_of_subset ha
    exact (lower hn B s D small).trans_eq (congrArg (surv B o s) e)
  have ub := upper hn sub (show Disjoint R D from
    disjoint_sdiff_self_right.mono_left hr) Subset.rfl
  have use := (surv_anti hn B u (union_subset (hr.trans ha) (show D ⊆ T from sdiff_subset))).trans ub
  refine use.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l (exp_pos _).le)
  rw [mul_assoc,← exp_add,sub_eq_add_neg (fullCharge B o s A),neg_add_cancel_left]
  simp only [charge,saving,← sum_neg_distrib,neg_sub,D]
  exact le_rfl
#print axioms comparison

end Response.Zigzag.Replica.FibreRepair.Transition
end
