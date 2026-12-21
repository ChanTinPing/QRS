module

public import Response.Regular.StepMass
@[expose] public section

noncomputable section
namespace Response.Regular

variable {B : Type*} [Fintype B] {H J : B → B → ℝ} {μ : B → ℝ} {t : ℝ}
variable (pos : ∀ a b, 0 ≤ H a b) (sym : ∀ a b, H a b = H b a)
    (jp : ∀ a b, 0 ≤ J a b) (supp : ∀ a b, 0 < H a b → 0 < J a b)
    (ht : 0 ≤ t) (hb : t ≤ 1/2) (hard rare : B → Bool)

include pos sym supp ht hb in
theorem step_pos {a b : B} (h : 0 < H a b) : 0 < stepMass H J hard rare t a b := by
  have u := h.trans_le (out_bound pos _ _)
  have v := h.trans_le ((sym a b).trans_le (out_bound pos _ _))
  apply pos_of_mul_pos_right _ u.le
  rw [step_scaled pos]
  exact rare_pos ht hb h (mul_pos (supp _ _ h) (mul_pos u v)) _ _ _

include pos sym jp supp ht hb in
theorem step_scaled_sum (a : B) :
    out H a * stepNorm H J hard rare t a =
      ∑ b, rareMass t (H a b) (productTable J (out H) a b) (hard a) (hard b) (rare a) := by
  simp_rw [← step_scaled pos, ← Finset.mul_sum]
  rcases (out_nn pos a).eq_or_lt with e | h
  · rw [← e,zero_mul,zero_mul]
  have s : 0 < ∑ b, stepMass H J hard rare t a b := by
    obtain ⟨b,m,l⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => pos a j)).mp h
    exact Finset.sum_pos' (fun j _ => step_nn pos jp ht hb hard rare a j)
      ⟨b,m,step_pos pos sym supp ht hb hard rare l⟩
  simp only [stepNorm,s,ite_true]

include pos jp ht hb in
theorem test_nn (mp : ∀ a, 0 < μ a) (a b : B) :
    0 ≤ wordTest H J hard rare t μ a b :=
  div_nonneg (step_nn pos jp ht hb hard rare a b) (mul_nonneg (jp a b) (mp b).le)

include pos sym supp ht hb in
theorem test_pos (mp : ∀ a, 0 < μ a) {a b : B} (h : 0 < H a b) :
    0 < wordTest H J hard rare t μ a b :=
  div_pos (step_pos pos sym supp ht hb hard rare h) (mul_pos (supp _ _ h) (mp b))

include pos supp in
theorem test_ratio (hard rare : B → Bool) (t : ℝ) (mp : ∀ a, 0 < μ a)
    {a b : B} (h : 0 < H a b) :
    wordTest H J hard rare t μ a b =
      rareMass t (H a b) (productTable J (out H) a b) (hard a) (hard b) (rare a) /
        edgeFactor J H μ a b := by
  have u := h.trans_le (out_bound pos _ _)
  have v := supp _ _ h
  have w := mp b
  rw [← step_scaled pos]
  unfold wordTest edgeFactor
  field_simp

end Response.Regular
