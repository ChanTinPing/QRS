module

public import Response.Regular.Compatible
@[expose] public section

noncomputable section
namespace Response.Regular

variable {B : Type*} [Fintype B]
variable {H J : B → B → ℝ} {μ : B → ℝ} {t : ℝ}
    (pos : ∀ a b, 0 ≤ H a b) (sym : ∀ a b, H a b = H b a)
    (jp : ∀ a b, 0 ≤ J a b) (supp : ∀ a b, 0 < H a b → 0 < J a b)
    (ht : 0 ≤ t) (hb : t ≤ 1/2) (hard rare : B → Bool)
    (ordinary : ∀ a, rare a = false → 0 < out H a)
    (avail : ∀ a, ∃ b, 0 < out H b ∧ 0 < J a b)

include pos sym jp supp ht hb ordinary avail in
theorem step_total_pos (a : B) : 0 < ∑ b, stepMass H J hard rare t a b := by
  apply Finset.sum_pos' (fun b _ => step_nn pos jp ht hb hard rare a b)
  cases e : rare a with
  | true =>
    obtain ⟨b,u,v⟩ := avail a
    exact ⟨b,Finset.mem_univ _,by simpa only [stepMass,e,ite_true] using mul_pos v u⟩
  | false =>
    obtain ⟨b,m,l⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => pos a j)).mp (ordinary a e)
    exact ⟨b,m,step_pos pos sym supp ht hb hard rare l⟩

include pos supp in
theorem step_forbidden (t : ℝ) {a b : B} (z : J a b = 0) :
    stepMass H J hard rare t a b = 0 := by
  have h : H a b = 0 := le_antisymm (le_of_not_gt fun h => (supp _ _ h).ne' z) (pos _ _)
  unfold stepMass
  cases hard a <;> cases hard b <;> simp [productTable,gauge,h,z]

def testFactor (H J : B → B → ℝ) (hard rare : B → Bool) (t : ℝ) (μ : B → ℝ)
    (a b : B) := wordTest H J hard rare t μ a b / stepNorm H J hard rare t a

include pos sym jp supp ht hb ordinary avail in
theorem test_normalized (mp : ∀ a, 0 < μ a) (a : B) :
    (∑ b, J a b * μ b * testFactor H J hard rare t μ a b) = 1 := by
  have s := step_total_pos pos sym jp supp ht hb hard rare ordinary avail a
  have eq (b) : J a b * μ b * wordTest H J hard rare t μ a b = stepMass H J hard rare t a b := by
    rcases (jp a b).eq_or_lt with z | v
    · rw [step_forbidden pos supp hard rare t z.symm,← z,zero_mul,zero_mul]
    · exact mul_div_cancel₀ _ (mul_pos v (mp b)).ne'
  simp only [testFactor,← mul_div_assoc,eq]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  simp only [stepNorm,s,ite_true]
  exact div_self s.ne'

end Response.Regular
