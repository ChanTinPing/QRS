module

public import Response.ER.Empirical
@[expose] public section
open Equiv Finset Real Response.Regular
noncomputable section
namespace Response.ER.Profile
open Probe
variable {V A D : Type} [Fintype V] [DecidableEq V]
  [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

def within (d : V → D) (degree : A → D) (t : A → ℕ) :=
  ∑ a : V → A, if histogram a = t ∧ degree ∘ a = d then (1:ℝ) else 0

omit [Fintype D] in
theorem within_comp (d : V → D) (degree : A → D) (t : A → ℕ) (σ : Perm V) :
    within (d ∘ σ) degree t = within d degree t := by
  let e := σ.symm.arrowCongr (Equiv.refl A)
  unfold within
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl
  intro a _
  have he : e a = a ∘ σ := by ext; simp [e]
  have hh : degree ∘ (a ∘ σ) = d ∘ σ ↔ degree ∘ a = d :=
    ⟨fun h => funext fun i => by simpa using congrFun h (σ.symm i),
      fun h => congrArg (fun g => g ∘ σ) h⟩
  simp only [he,histogram_comp,hh]

theorem within_eq (a : V → A) (degree : A → D) :
    ways V (histogram (degree ∘ a)) * within (degree ∘ a) degree (histogram a) =
    ways V (histogram a) := by
  have ht (d : V → D) : (if histogram d = histogram (degree ∘ a) then
      (1:ℝ) else 0) * within (degree ∘ a) degree (histogram a) =
      within d degree (histogram a) := by
    split
    · rename_i h
      obtain ⟨σ,hh⟩ := same_counts h.symm
      rw [← hh,within_comp,one_mul]
    · rename_i h
      rw [zero_mul,within]
      symm
      apply sum_eq_zero
      intro w _
      split
      · rename_i hh
        obtain ⟨σ,hσ⟩ := same_counts hh.1.symm
        apply False.elim
        apply h
        rw [← hh.2,← hσ,← Function.comp_assoc,histogram_comp]
      · rfl
  unfold ways
  rw [sum_mul]
  simp only [ht]
  unfold within
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  by_cases hw : histogram w = histogram a
  · simp [hw]
  simp [hw]

omit [Fintype D] in
theorem within_nonneg (d : V → D) (degree : A → D) (t : A → ℕ) :
    0 ≤ within d degree t := sum_nonneg fun _ _ => by split <;> norm_num

theorem within_bounds (a : V → A) (degree : A → D) (p : Probe.Law A) (q : Probe.Law D)
    (hp : Typical V p (histogram a)) (hq : Typical V q (histogram (degree ∘ a))) :
    let n := (Fintype.card V:ℝ)
    let W := within (degree ∘ a) degree (histogram a)
    exp (n*(entropy p - entropy q)) ≤ (n+1)^Fintype.card A * W ∧
      W ≤ (n+1)^Fintype.card D * exp (n*(entropy p - entropy q)) := by
  obtain ⟨hl,hu⟩ := ways_bounds p hp
  obtain ⟨hl',hu'⟩ := ways_bounds q hq
  have hh := within_nonneg (degree ∘ a) degree (histogram a)
  rw [← within_eq a degree] at hl hu
  let n := (Fintype.card V:ℝ)
  have he : exp (n * (entropy p - entropy q)) * exp (n * entropy q) =
      exp (n * entropy p) := by rw [← exp_add]; congr 1; ring
  dsimp only
  constructor
  · apply le_of_mul_le_mul_right _ (exp_pos (n * entropy q))
    rw [he]
    apply hl.trans
    rw [mul_assoc,mul_comm (within _ _ _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu' hh) (by positivity)
  · apply le_of_mul_le_mul_right _ (exp_pos (n * entropy q))
    rw [mul_assoc _ (exp _) (exp _),he]
    apply le_trans (mul_le_mul_of_nonneg_left hl' hh)
    rw [mul_left_comm,mul_comm (within _ _ _)]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
end Response.ER.Profile
