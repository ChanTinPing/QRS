module

public import Response.Regular.Balance
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}

omit [DecidableEq C] in
theorem single_balance {p : ℝ} (hk : 0 < (Fintype.card C:ℝ))
    (h : Balanced (Fintype.card C) d p) (a : Option C) :
    let k := Fintype.card C
    let x := portMass p a
    let y := plantedLetter C (centreHard k d p) a
    1/(4*k:ℝ) ≤ x ∧ 0 ≤ y ∧ y ≤ 2/k ∧ x ≤ 4/3*y ∧ y ≤ 4/3*x := by
  intro k x y
  have step {t : ℝ} (ht : 1/20 ≤ t) (hu : t ≤ 1/10)
      (u : (k:ℝ)*x ∈ Set.Icc (9*t) (11*t)) (v : (k:ℝ)*y ∈ Set.Icc (9*t) (11*t)) :
      1/(4*k:ℝ) ≤ x ∧ 0 ≤ y ∧ y ≤ 2/k ∧ x ≤ 4/3*y ∧ y ≤ 4/3*x := by
    have pos : 0 < (k:ℝ) := hk
    rw [div_le_iff₀ (by positivity),le_div_iff₀ pos]
    obtain ⟨a,b⟩ := u
    obtain ⟨c,e⟩ := v
    refine ⟨by linarith,pos_of_mul_pos_right (show 0 < (k:ℝ)*y by linarith) pos.le |>.le,
      by linarith,?_,?_⟩
    all_goals apply le_of_mul_le_mul_left _ pos; linarith
  rcases h with ⟨a₁,a₂,a₃,a₄⟩
  cases a with
  | some c =>
    apply step (t:=1/10) (by norm_num) (by norm_num)
    · norm_num; exact a₁
    · dsimp [k,y,plantedLetter,centreHard]
      rw [mul_div_cancel₀ _ hk.ne']
      norm_num at a₃ ⊢; exact a₃
  | none =>
    apply step (t:=1/20) (by norm_num) (by norm_num)
    · dsimp [x,portMass,rowScale,plantedLetter]
      rw [mul_one]
      norm_num; exact a₂
    · dsimp [k,y,plantedLetter,centreHard]
      rw [mul_div_cancel₀ _ hk.ne',sub_sub_cancel]
      norm_num; exact a₄

theorem paired_balance {p : ℝ} (hk : 0 < (Fintype.card C:ℝ))
    (h : Balanced (Fintype.card C) (d+1) p)
    (hz : 0 < Z p (Fintype.card C) (d+1)) (a : Labels C) :
    let k := (Fintype.card C:ℝ)
    let x := pairPort p a
    let y := fiber (centres (C:=C) (d:=d)) (pairedLaw p) a
    1/(16*k^2) ≤ x ∧ x ≤ 2*y ∧ y ≤ 2*x := by
  intro k x y
  unfold x y pairPort
  rw [paired_centres hz a]
  obtain ⟨i,j,_,g,f⟩ := single_balance hk h a.1
  obtain ⟨i',j',_,g',f'⟩ := single_balance hk h a.2
  have l := (by positivity : 0 ≤ 1/(4*k)).trans i
  have r := (by positivity : 0 ≤ 1/(4*k)).trans i'
  refine ⟨?_,?_,?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul i i' (by positivity) l)
    unfold k
    field_simp
    ring
  · linarith only [mul_le_mul g g' r (by positivity),mul_nonneg j j']
  · linarith only [mul_le_mul f f' j' (by positivity),mul_nonneg l r]

end Response.Regular
