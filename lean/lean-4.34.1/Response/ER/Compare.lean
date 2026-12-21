module

public import Response.ER.Feature
@[expose] public section
open Matrix Finset Real Set
noncomputable section
namespace Response.ER
variable {V I Ω : Type} {k : ℕ}

theorem weak_two_samples [Fintype V] [Fintype I]
    {B : Matrix (V ⊕ I) (V ⊕ I) ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hb : B.PosSemidef) (h : ∀ i j, B i j ∈ Icc (0:ℝ) t)
    (m : ℕ) {p : V → ℝ} {r : I → ℝ} (hp : ∑ i, p i = 1) (hr : ∑ i, r i = 1) :
    (∑ i, p i * ∑ j, p j * (t-B (.inl i) (.inl j))^(alpha m)) +
    (∑ a, r a * ∑ b, r b * (t-B (.inr a) (.inr b))^(alpha m)) ≤
    2 * ∑ i, p i * ∑ a, r a * (t-B (.inl i) (.inr a))^(alpha m) := by
  rcases ht.eq_or_lt with h0|ht
  · subst t
    have hz (i j) := le_antisymm (h i j).2 (h i j).1
    simp [hz,Real.zero_rpow (alpha_pos m).ne']
  exact two_samples ht hb h m hp hr

theorem finite_comparison [Fintype V] [Fintype I] [Fintype Ω] (hk : 2 ≤ k)
    {w : Ω → ℝ} (hw : ∀ o, 0 ≤ w o) (s : Ω → Solutions V k) (u : I → UnitInterval)
    (m : ℕ) {p : V → ℝ} {r : I → ℝ} (hp : ∑ i, p i = 1) (hr : ∑ i, r i = 1)
    (hp' : ∀ i, 0 ≤ p i) :
    (∑ i, p i * ∑ j, p j * (average w s (fun t => survives (addEdge t i j)))^(alpha m)) +
    (∑ a, r a * ∑ b, r b * (average w s survives * q k (u a) (u b))^(alpha m)) ≤
    2 * ∑ i, p i * ∑ a, r a * (average w s (fun t => mark t i (u a)))^(alpha m) := by
  have ha : 0 ≤ average w s survives :=
    sum_nonneg (fun o _ => mul_nonneg (hw o) (survives_mem (s o)).1)
  have h := weak_two_samples ha (kernel_psd hw s u) (kernel_mem hk hw s u) m hp hr
  have hf (a b : I) : average w s survives - kernel w s u (.inr a) (.inr b) =
      average w s survives * q k (u a) (u b) := by
    simp only [kernel,Matrix.of_apply,average,← sum_sub_distrib,← mul_sub,shared_field hk,sum_mul,
      mul_assoc]
  have ht (i : V) (a : I) : average w s survives - kernel w s u (.inl i) (.inr a) =
      average w s (fun t => mark t i (u a)) := by
    simp only [kernel,Matrix.of_apply,average,← sum_sub_distrib,← mul_sub,shared_mark hk]
  simp_rw [hf,ht] at h
  apply le_trans _ h
  apply add_le_add_left
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hp' i)
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hp' j)
  apply rpow_le_rpow _ _ (alpha_pos m).le
  · exact sum_nonneg (fun o _ => mul_nonneg (hw o) (survives_mem _).1)
  simp only [kernel,Matrix.of_apply,average,← sum_sub_distrib,← mul_sub]
  exact sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (edge_survives (s o) i j) (hw o)

end Response.ER
