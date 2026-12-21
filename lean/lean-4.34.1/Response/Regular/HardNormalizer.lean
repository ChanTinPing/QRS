module

public import Response.Regular.CappedSoftRow
public import Response.Regular.Compatible
public import Response.Regular.PlantedLog
@[expose] public section

noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C] [DecidableEq C]

theorem hard_normalizer {p q : ℝ} {r m : Labels C → ℝ} (a : Labels C)
    (hp : 0 ≤ p) (hl : p < 1) (hq : 1/2 ≤ q)
    (pos : ∀ b, 0 ≤ r b) (unit : ∑ b, r b = 1)
    (rows : ∀ i, (∑ j, r (i,j)) ≤ 1/8)
    (cols : ∀ j, (∑ i, r (i,j)) ≤ 1/8)
    (nn : ∀ b, 0 ≤ m b)
    (lo : ∀ b, hardPair b = true → tensor q p a b * r b / 2 ≤ m b) :
    1/16 ≤ ∑ b, m b := by
  let R := fun (i : Option C) (b : Labels C) => if b.1 = i then r b else 0
  let S := fun (j : Option C) (b : Labels C) => if b.2 = j then r b else 0
  have x (i) : (∑ b, R i b) ≤ 1/8 := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simpa [R] using rows i
  have y (j) : (∑ b, S j b) ≤ 1/8 := by
    rw [Fintype.sum_prod_type]
    simpa [S] using cols j
  have rn (i b) : 0 ≤ R i b := by unfold R; split; exact pos _; exact le_rfl
  have sn (i b) : 0 ≤ S i b := by unfold S; split; exact pos _; exact le_rfl
  have e (b) : r b ≤ 8*m b + R a.1 b + S a.2 b + R none b + S none b := by
    have mr := rn a.1 b
    have ms := sn a.2 b
    have nr := rn none b
    have ns := sn none b
    by_cases i : b.1 = a.1
    · rw [show R a.1 b = r b by simp [R,i]]
      linarith [nn b]
    by_cases j : b.2 = a.2
    · rw [show S a.2 b = r b by simp [S,j]]
      linarith [nn b]
    by_cases k : b.1 = none
    · rw [show R none b = r b by simp [R,k]]
      linarith [nn b]
    by_cases l : b.2 = none
    · rw [show S none b = r b by simp [S,l]]
      linarith [nn b]
    have f : hardPair b = true := by
      rcases b with ⟨_ | i,_ | j⟩ <;> first | rfl | exact (k rfl).elim | exact (l rfl).elim
    have h : 0 < q := by linarith
    have tp : 0 < tensor q p a b :=
      mul_pos (off_pos h hl (Ne.symm i)) (off_pos h hl (Ne.symm j))
    have z := ((tensor_range hp hl h.le a b).2.2.resolve_left tp.ne')
    have w : 1/4 ≤ tensor q p a b := by nlinarith
    linarith only [lo b f,mul_le_mul_of_nonneg_right w (pos b),mr,ms,nr,ns]
  have g := Finset.sum_le_sum (s:=Finset.univ) fun b _ => e b
  simp only [unit,Finset.sum_add_distrib,← Finset.mul_sum] at g
  linarith only [g,x a.1,x none,y a.2,y none]

end Response.Regular
