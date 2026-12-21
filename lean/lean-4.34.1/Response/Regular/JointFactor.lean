module

public import Response.Regular.HardJoint
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {p : ℝ}

theorem transfer_normalized (β : ℝ) (u b : Option C) :
    ∑ a, transferLetter β a u b = 1 := by
  have h : ∑ a, jumpOrder a b = 0 := by
    rw [Fintype.sum_option]
    cases b with
    | none => simp [jumpOrder]
    | some j =>
      have e (a : C) : jumpOrder (some a) (some j) = 1 - if a = j then 1 else 0 := by
        by_cases g : a = j <;> simp [g,jumpOrder]
      simp_rw [e]
      rw [Finset.sum_sub_distrib]
      simp [jumpOrder]
  by_cases v : u = none
  · simp [transferLetter,v,Finset.sum_add_distrib,← Finset.mul_sum,h]
  · simp [transferLetter,v]

theorem joint_factor (fp : (1-Fintype.card C*p)*Z p (Fintype.card C) d = Y p (Fintype.card C) d)
    (hz : 0 < Z p (Fintype.card C) d) (hy : 0 < Y p (Fintype.card C) d)
    (i : Fin (d+1)) (a u b : Option C) :
    signalJoint p i a u b =
      headTable p d u b * transferLetter (switchRate p (Fintype.card C) d) a u b := by
  cases a with
  | some j => exact hard_joint fp hz hy i j u b
  | none =>
    have e : ∑ a, signalJoint p i a u b = headTable p d u b := by
      unfold signalJoint
      rw [Finset.sum_comm,← selected_site p i]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : portPair x i = (u,b) <;> simp [h]
    let β := switchRate p (Fintype.card C) d
    have h : ∑ a, headTable p d u b * transferLetter β a u b = headTable p d u b := by
      rw [← Finset.mul_sum,transfer_normalized,mul_one]
    rw [Fintype.sum_option] at e h
    simp_rw [hard_joint fp hz hy i _ u b] at e
    exact add_right_cancel (e.trans h.symm)

end Response.Regular
