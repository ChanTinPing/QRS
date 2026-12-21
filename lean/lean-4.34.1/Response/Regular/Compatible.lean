module

public import Response.Regular.LocalLimit
@[expose] public section

noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C] [DecidableEq C]

theorem off_cross {r : Labels C → ℝ} (pos : ∀ a, 0 ≤ r a)
    (unit : ∑ a, r a = 1) (a : Labels C)
    (small : (∑ j, r (a.1,j)) + (∑ i, r (i,a.2)) < 1) :
    ∃ b, 0 < r b ∧ a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
  by_contra! h
  let R := fun b : Labels C => if b.1 = a.1 then r b else 0
  let S := fun b : Labels C => if b.2 = a.2 then r b else 0
  have cover (b) : r b ≤ R b + S b := by
    unfold R S
    split <;> split
    · linarith [pos b]
    · simp
    · simp
    · rename_i e f
      by_contra! u
      exact f (h b (by simpa using u) (Ne.symm e)).symm
  have g := Finset.sum_le_sum (s:=Finset.univ) fun b _ => cover b
  rw [unit,Finset.sum_add_distrib] at g
  have x : (∑ b, R b) = ∑ j, r (a.1,j) := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp [R]
  have y : (∑ b, S b) = ∑ i, r (i,a.2) := by
    rw [Fintype.sum_prod_type]
    simp [S]
  rw [x,y] at g
  exact small.not_ge g

omit [Fintype C] in
theorem off_pos {p q : ℝ} (hq : 0 < q) (hl : p < 1)
    {a b : Option C} (e : a ≠ b) : 0 < kernel q p a b := by
  have u := sub_pos.mpr hl
  cases a with
  | none => cases b <;> simp only [kernel] <;> positivity
  | some i =>
    cases b with
    | none => exact div_pos hq u
    | some j =>
      have x : i ≠ j := fun h => e (congrArg some h)
      rw [kernel,if_neg x]
      positivity

theorem compatible_output {r : Labels C → ℝ} {p q : ℝ} {d : ℕ}
    (pos : ∀ a, 0 ≤ r a) (unit : ∑ a, r a = 1)
    (hk : 5 ≤ (Fintype.card C:ℝ)) (hq : 0 < q) (hl : p < 1)
    (bl : Balanced (Fintype.card C) d p)
    (rows : ∀ i, (∑ j, r (i,j)) = portMass p i)
    (cols : ∀ j, (∑ i, r (i,j)) = portMass p j)
    (a : Labels C) :
    ∃ b, 0 < r b ∧ 0 < tensor q p a b := by
  have h : 0 < (Fintype.card C:ℝ) := by linarith
  have u := port_bounds h bl
  have g : 2/(Fintype.card C:ℝ) < 1/2 := (div_lt_iff₀ h).mpr (by linarith)
  obtain ⟨b,l,x,y⟩ := off_cross pos unit a (by
    rw [rows,cols]; linarith only [u a.1,u a.2,g])
  exact ⟨b,l,mul_pos (off_pos hq hl x) (off_pos hq hl y)⟩

end Response.Regular
