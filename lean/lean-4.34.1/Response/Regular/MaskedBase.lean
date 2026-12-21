module

public import Response.Regular.StarSetCost
public import Response.Regular.TestCaps
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {p : ℝ}

theorem masked_letter (hp : 0 ≤ p) (hl : p ≤ 1/2)
    (small : Fintype.card C*p ≤ 1) (hq : q p (Fintype.card C) ≠ 0)
    (a b : Option C) (s : Bool) :
    kernel (q p (Fintype.card C)) p a b * portMass p b ≤
      2 * (kernel (q p (Fintype.card C)) p (if s then none else a) b * portMass p b) := by
  have w : 0 < 1-p := by linarith
  have mm : 0 ≤ plantedLetter C p b := by
    cases b
    · exact sub_nonneg.mpr small
    · exact hp
  rw [kernel_weight w.ne' hq,kernel_weight w.ne' hq]
  have r : 1/2 ≤ rowScale p a := by cases a <;> unfold rowScale <;> linarith
  have l : 0 < rowScale p a := by linarith
  cases s with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    have m : 0 ≤ (if allowed a b then plantedLetter C p b else 0) / rowScale p a :=
      div_nonneg (by split; exact mm; exact le_rfl) l.le
    linarith
  | true =>
    simp only [↓reduceIte,ite_eq_left (show allowed none b from trivial),
      show rowScale p (none : Option C) = 1 from rfl,div_one]
    rw [div_le_iff₀ l]
    split
    · linarith only [mul_le_mul_of_nonneg_left r mm]
    · positivity

theorem masked_base (hp : 0 < p) (hl : p ≤ 1/2) (small : Fintype.card C*p < 1)
    (a b : Labels C) (s t : Bool) :
    0 ≤ letterBase p a b ∧ letterBase p a b ≤ 4 * letterBase p (mask a (s,t)) b := by
  have h : p < 1 := by linarith
  have g : 0 < q p (Fintype.card C) := by unfold q; nlinarith
  have pos (i j : Option C) : 0 ≤ kernel (q p (Fintype.card C)) p i j * portMass p j :=
    mul_nonneg (kernel_limit g.le hp.le h i j).1 (port_pos hp h small j).le
  have e (u : Labels C) : letterBase p u b =
      (kernel (q p (Fintype.card C)) p u.1 b.1 * portMass p b.1) *
      (kernel (q p (Fintype.card C)) p u.2 b.2 * portMass p b.2) := by
    unfold letterBase pairPort tensor
    ring
  rw [e,e]
  refine ⟨mul_nonneg (pos _ _) (pos _ _),?_⟩
  have k := masked_letter hp.le hl small.le g.ne' a.1 b.1 s
  have l := masked_letter hp.le hl small.le g.ne' a.2 b.2 t
  exact (mul_le_mul k l (pos _ _) ((pos _ _).trans k)).trans_eq (by unfold mask; ring)

end Response.Regular
