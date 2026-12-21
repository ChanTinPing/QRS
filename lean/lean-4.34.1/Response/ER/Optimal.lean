module

public import Response.ER.Times
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Delay

theorem optimal (B : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (V C : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
      [Fintype C] [DecidableEq C] (T : Finset C), T.card = 3 →
      ∀ {M j : ℕ}, (M:ℝ) ≤ B * Fintype.card V → j ≤ Fintype.card V →
      time V C M j - time V C M 0 ≤
        K * Fintype.card V * ((j:ℝ)/Fintype.card V)^((3:ℝ)/83) := by
  obtain ⟨D,hd,hD⟩ := delay B
  refine ⟨(2+D)*28,by positivity,?_⟩
  intro V C _ _ _ _ _ T hT M j hM hj
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by unfold n; positivity
  have h (i : ℕ) (hi : i ∈ range j) : time V C M (i+1) - time V C M i ≤
      ((2+D) * n^((80:ℝ)/83)) * ((i:ℝ)+1)^(-(80:ℝ)/83) := by
    have hh : 1 ≤ n / (i+1) := by
      apply (one_le_div (by positivity)).mpr
      unfold n
      exact_mod_cast (show i+1 ≤ Fintype.card V from (mem_range.mp hi).trans_le hj)
    obtain ⟨r,hr,hb⟩ := round hh hd.le
    conv_rhs at hb => rw [Real.div_rpow hn.le (by positivity),div_eq_mul_inv,← Real.rpow_neg (by positivity),← mul_assoc,← neg_div]
    apply le_trans _ hb
    by_cases hm : r ≤ M
    · exact sum_step V C (fun v => hD T hT hM v i r hr hm)
    exact (crude V C M i).trans ((show (M:ℝ) ≤ r by exact_mod_cast (by omega : M ≤ r)).trans
      (le_add_of_nonneg_right (by positivity)))
  have hv := sum_le_sum h
  rw [sum_range_sub (time V C M),← mul_sum] at hv
  apply hv.trans
  apply (mul_le_mul_of_nonneg_left (heads j) (by positivity : 0 ≤ (2+D)*n^((80:ℝ)/83))).trans_eq
  change _ = _ * n * ((j:ℝ)/n)^((3:ℝ)/83)
  rw [Real.div_rpow (by positivity) hn.le]
  have he : n^((80:ℝ)/83) * n^((3:ℝ)/83) = n := by
    rw [← Real.rpow_add hn]
    norm_num
  field_simp
  linarith only [congrArg (fun z : ℝ => (j:ℝ)^((3:ℝ)/83)*z) he]

theorem interval (V C : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    {a b M : ℕ} (hab : a ≤ b) (hb : b ≤ M) (j : ℕ) :
    ((b:ℝ)-a) * (H (draw V) (win C j) b ∅ - H (draw V) (win C 0) a ∅)
      ≤ time V C M j - time V C M 0 := by
  let g (i : ℕ) := H (draw V) (win C j) i ∅ - H (draw V) (win C 0) i ∅
  unfold time
  rw [← sum_sub_distrib]
  have hn (i : ℕ) : 0 ≤ g i :=
    sub_nonneg.mpr (plain_mono (draw V) i (fun G => win_order C G (Nat.zero_le j)) ∅)
  have hs : Ico a b ⊆ range M := fun i hi =>
    mem_range.mpr ((mem_Ico.mp hi).2.trans_le hb)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := g) hs (fun i _ _ => hn i))
  have he : ((b:ℝ)-a) = ((Ico a b).card:ℝ) := by rw [Nat.card_Ico,Nat.cast_sub hab]
  rw [he,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  exact sub_le_sub (H_anti _ _ (shrinking C j) (mem_Ico.mp hi).2.le ∅)
    (H_anti _ _ (shrinking C 0) (mem_Ico.mp hi).1 ∅)

/-- Uniform discrete energy transfer. Each vertex deletion may be chosen after
the entire prefix has been seen. -/
theorem transfer (B : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (V C : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
      [Fintype C] [DecidableEq C], 3 ≤ Fintype.card C →
      ∀ {a b j : ℕ}, a ≤ b → (b:ℝ) ≤ B * Fintype.card V → j ≤ Fintype.card V →
      ((b:ℝ)-a) * (H (draw V) (win C j) b ∅ - H (draw V) (win C 0) a ∅) ≤
        K * Fintype.card V * ((j:ℝ)/Fintype.card V)^((3:ℝ)/83) := by
  obtain ⟨K,hk,h⟩ := optimal B
  refine ⟨K,hk,?_⟩
  intro V C _ _ _ _ _ hc a b j hab hb hj
  obtain ⟨T,_,hT⟩ := exists_subset_card_eq (s := (univ : Finset C))
    (by rw [card_univ]; exact hc : 3 ≤ (univ : Finset C).card)
  exact (interval V C hab le_rfl j).trans (h V C T hT hb hj)
end Response.ER.Delay
