module

public import Response.ER.Letters
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Channel
variable {k : ℕ} (p : Letter k) (ps : List (Letter k)) (a b : Fin k)

theorem mark_step (s : State k) (f : State k → ℝ) :
    step p f s = f s + ∑ i, p.p i * (f (s.erase i)-f s) := by
  simp only [step,mul_sub,sum_sub_distrib,← sum_mul]
  ring

theorem addA : A (p::ps) a = (1-p.p a)*A ps a := by
  let f : State k → ℝ := fun s => if a ∈ s then 1 else 0
  have he : step p f = fun s => (1-p.p a)*f s := by
    funext s
    rw [mark_step,sum_eq_single_of_mem a (mem_univ _)]
    · have : f (s.erase a) = 0 := by simp [f]
      rw [this]; ring
    intro i _ hi
    simp [f,hi.symm]
  change E ps (step p f) = (1-p.p a)*E ps f
  rw [he]
  simpa using linear ps (1-p.p a) 0 f f

theorem addC (hab : b ≠ a) : C (p::ps) a b ≤
    (1-p.p a)*C ps a b + p.p b*A ps a := by
  let f : State k → ℝ := fun s => if a ∈ s ∧ b ∉ s then 1 else 0
  let g : State k → ℝ := fun s => if a ∈ s then 1 else 0
  change E ps (step p f) ≤ (1-p.p a)*E ps f + p.p b*E ps g
  rw [← linear]
  apply mono ps
  intro s
  rw [mark_step,← add_sum_erase _ _ (mem_univ a),
    sum_eq_single_of_mem b (mem_erase.mpr ⟨hab,mem_univ b⟩)]
  · have ha : f (s.erase a) = 0 := by simp [f]
    have hb : f (s.erase b) = g s := by simp [f,g,hab.symm]
    rw [ha,hb]
    linarith [mul_nonneg (p.nn b) (show 0 ≤ f s by unfold f; split <;> simp)]
  intro i hi hn
  have h := (mem_erase.mp hi).1
  simp [f,h.symm,hn.symm]
end Response.ER.Channel
