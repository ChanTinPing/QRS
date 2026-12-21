module

public import ZigzagCellActivities
public import ZigzagPlacementScale
@[expose] public section

/-! Activity estimates for arbitrary finite row and column capacities. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

private theorem capacity_desc_sum {I : Type} [Fintype I] (a : I → ℕ) {c x i : ℕ}
    (hi : 0 < i) (cap : ∀ j, a j ≤ c) (hx : ∑ j, a j ≤ x) :
    (∑ j, (a j).descFactorial i) ≤ x*(c-1).descFactorial (i-1) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [Nat.succ_sub_one]
  refine (sum_le_sum (g:=fun j => a j*(c-1).descFactorial l) (fun j _ => ?_)).trans ?_
  · cases h : a j with
    | zero => simp [Nat.descFactorial_succ]
    | succ m =>
      rw [Nat.succ_descFactorial_succ]
      apply Nat.mul_le_mul_left
      simp only [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left _ (Nat.choose_mono _ (by have := cap j; omega))
  · rw [← sum_mul]
    exact Nat.mul_le_mul_right _ hx

private theorem capacity_choose_sum {I : Type} [Fintype I] (a : I → ℕ) {b x i : ℕ}
    (hi : 0 < i) (hb : 0 < b) (cap : ∀ j, a j ≤ b) (hx : ∑ j, a j ≤ x) :
    (∑ j, ((a j).choose i:ℝ)) ≤ ((x:ℝ)/b)*(b.choose i:ℝ) := by
  have h := capacity_desc_sum a hi cap hx
  have f : 0 < (i.factorial:ℝ) := by positivity
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have fact : (b:ℝ)*((b-1).descFactorial (i-1):ℝ) = (i.factorial:ℝ)*(b.choose i:ℝ) := by
    obtain ⟨B,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    norm_num only [Nat.succ_sub_one]
    exact_mod_cast (Nat.succ_descFactorial_succ B l).symm.trans (Nat.descFactorial_eq_factorial_mul_choose _ _)
  have hr : (∑ j, ((a j).choose i:ℝ))*(i.factorial:ℝ) ≤ (x:ℝ)*((b-1).descFactorial (i-1):ℝ) := by
    have h' : (∑ j, ((a j).descFactorial i:ℝ)) ≤ (x:ℝ)*((b-1).descFactorial (i-1):ℝ) := by exact_mod_cast h
    simp_rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,← mul_sum] at h'
    rw [mul_comm,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
    exact h'
  apply le_of_mul_le_mul_right _ (mul_pos f bp)
  calc
    _ = ((∑ j, ((a j).choose i:ℝ))*(i.factorial:ℝ))*b := by ring
    _ ≤ ((x:ℝ)*((b-1).descFactorial (i-1):ℝ))*b := mul_le_mul_of_nonneg_right hr bp.le
    _ = x*((b:ℝ)*((b-1).descFactorial (i-1):ℝ)) := by ring
    _ = _ := by rw [fact]; field_simp [bp.ne']

variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq X]

theorem cellActivity_le_placementTerm (V : Finset X) (row : I → Finset X) (column : J → Finset X)
    {b c i : ℕ} (hb : 0 < b) (hv : b < V.card) (hi : 2 ≤ i)
    (rowCap : ∀ j, (row j ∩ V).card ≤ b) (columnCap : ∀ j, (column j).card ≤ c)
    (rowTotal : ∑ j, (row j ∩ V).card ≤ V.card) (columnTotal : ∑ j, (column j).card ≤ V.card)
    (w : ℕ → ℝ) {K : ℝ} (Kn : 0 ≤ K) (wl : w i ≤ K*(2:ℝ)^(i.choose 2)) :
    (∑ t ∈ (cellCatalogue (J:=J) V row).filter (fun t => (cellVertices t).card = i),
      cellActivity V column (fun t => w (cellVertices t).card) t) ≤
      K*((V.card:ℝ)/b)*placementTerm V.card b c i := by
  rw [cellActivity_sum_size V row column w hi]
  let x := V.card
  have xn : (0:ℝ) ≤ x := by positivity
  have xp : (0:ℝ) < x := by unfold x; exact_mod_cast (show 0 < V.card by omega)
  have dr : (0:ℝ) < (x-b:ℕ) := by unfold x; exact_mod_cast Nat.sub_pos_of_lt hv
  have r := capacity_choose_sum (fun j => (row j ∩ V).card) (by omega : 0 < i) hb rowCap rowTotal
  have s : (∑ j, ((column j).card.descFactorial i:ℝ)) ≤ (x:ℝ)*((c-1).descFactorial (i-1):ℝ) :=
    by exact_mod_cast capacity_desc_sum (fun j => (column j).card) (by omega : 0 < i) columnCap columnTotal
  have P : ((x:ℝ)⁻¹)^i ≤ (1/((x-b:ℕ):ℝ))^i := by
    rw [one_div]
    exact pow_le_pow_left₀ (inv_nonneg.mpr xn) (inv_anti₀ dr (Nat.cast_le.mpr (Nat.sub_le _ _))) i
  refine (mul_le_mul (mul_le_mul (mul_le_mul wl P (by positivity) (by positivity))
    r (sum_nonneg fun _ _ => by positivity) (by positivity)) s (sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq ?_
  unfold placementTerm x
  ring

end Response.Zigzag.Replica.FibreRepair
