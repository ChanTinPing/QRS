module

public import Response.ER.Gram
@[expose] public section
open Matrix Finset Real Set
noncomputable section
namespace Response.ER
variable {V I Ω : Type} {k : ℕ}

theorem two_samples [Fintype V] [Fintype I]
    {B : Matrix (V ⊕ I) (V ⊕ I) ℝ} {t : ℝ}
    (ht : 0 < t) (hb : B.PosSemidef) (h : ∀ i j, B i j ∈ Icc (0:ℝ) t)
    (m : ℕ) {p : V → ℝ} {r : I → ℝ} (hp : ∑ i, p i = 1) (hr : ∑ i, r i = 1) :
    (∑ i, p i * ∑ j, p j * (t-B (.inl i) (.inl j))^(alpha m)) +
    (∑ a, r a * ∑ b, r b * (t-B (.inr a) (.inr b))^(alpha m)) ≤
    2 * ∑ i, p i * ∑ a, r a * (t-B (.inl i) (.inr a))^(alpha m) := by
  let A : Matrix (V ⊕ I) (V ⊕ I) ℝ := t⁻¹ • B
  have ha : A.PosSemidef := hb.smul (by positivity)
  have hab (i j) : A i j ∈ Icc (0:ℝ) 1 := by
    simp only [A,Matrix.smul_apply,smul_eq_mul,← div_eq_inv_mul]
    exact ⟨div_nonneg (h i j).1 ht.le,(div_le_one ht).mpr (h i j).2⟩
  have eq (i j) : (t-B i j)^(alpha m) = t^(alpha m) * (1-A i j)^(alpha m) := by
    rw [← mul_rpow ht.le (sub_nonneg.mpr (hab i j).2)]
    simp only [A,Matrix.smul_apply,smul_eq_mul,mul_sub,mul_one,← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
  have H := dyadic_comparison ha hab m (Sum.elim p (fun _ => 0)) (Sum.elim (fun _ => 0) r)
    (by simp [Fintype.sum_sum_type,hp]) (by simp [Fintype.sum_sum_type,hr])
  simp [pairTest,Fintype.sum_sum_type] at H
  have he := mul_le_mul_of_nonneg_left H (rpow_nonneg ht.le (alpha m))
  simp_rw [eq]
  simp only [mul_add,mul_sum] at he ⊢
  simpa only [mul_comm,mul_left_comm,mul_assoc] using he

abbrev Solutions (V : Type) (k : ℕ) := Finset (V → Fin k)
open scoped Classical in
def survives (s : Solutions V k) : ℝ := if s.Nonempty then 1 else 0
open scoped Classical in
def forced (s : Solutions V k) (i : V) (a : Fin k) : ℝ :=
  if s.Nonempty ∧ ∀ σ ∈ s, σ i = a then 1 else 0
def addEdge (s : Solutions V k) (i j : V) := s.filter (fun σ => σ i ≠ σ j)
def forbid (s : Solutions V k) (i : V) (a : Fin k) := s.filter (fun σ => σ i ≠ a)

theorem survives_mem (s : Solutions V k) : survives s ∈ Icc (0:ℝ) 1 := by
  unfold survives; split <;> simp

theorem forced_mem (s : Solutions V k) (i : V) (a : Fin k) :
    forced s i a ∈ Icc (0:ℝ) 1 := by unfold forced; split <;> simp

theorem forced_le (s : Solutions V k) (i : V) (σ : V → Fin k) (h : σ ∈ s) (a : Fin k) :
    forced s i a ≤ if σ i = a then 1 else 0 := by
  unfold forced
  split
  · rename_i hf
    simp [hf.2 σ h]
  split <;> norm_num

theorem forced_sum (s : Solutions V k) (i : V) : ∑ c, forced s i c ≤ survives s := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨σ,h⟩ := hs
    apply le_trans (sum_le_sum (fun a _ => forced_le s i σ h a))
    simp [survives,show s.Nonempty from ⟨σ,h⟩]
  simp [survives,forced,hs]

theorem forbid_survives (s : Solutions V k) (i : V) (a : Fin k) :
    survives (forbid s i a) = survives s - forced s i a := by
  classical
  unfold survives forced forbid
  simp only [Finset.filter_nonempty_iff]
  split_ifs <;> norm_num1
  all_goals grind [Finset.Nonempty]

theorem edge_survives (s : Solutions V k) (i j : V) :
    survives (addEdge s i j) ≤ survives s - ∑ c, forced s i c * forced s j c := by
  classical
  by_cases h : (addEdge s i j).Nonempty
  · obtain ⟨σ,hσ⟩ := h
    obtain ⟨hσ,hn⟩ := mem_filter.mp hσ
    have hz : (∑ c, forced s i c * forced s j c) ≤ 0 := by
      apply sum_nonpos
      intro c _
      apply le_trans (mul_le_mul (forced_le s i σ hσ c) (forced_le s j σ hσ c)
        (forced_mem s j c).1 (by split <;> norm_num))
      split_ifs <;> grind
    exact (survives_mem _).2.trans (by rw [show survives s = 1 by
      simp [survives,show s.Nonempty from ⟨σ,hσ⟩]]; linarith)
  rw [show survives (addEdge s i j) = 0 by simp [survives,h]]
  apply sub_nonneg.mpr
  exact le_trans (sum_le_sum fun c _ =>
    mul_le_of_le_one_right (forced_mem s i c).1 (forced_mem s j c).2) (forced_sum s i)
end Response.ER
