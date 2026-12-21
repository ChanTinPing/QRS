module

public import ERPosteriorMass
@[expose] public section

/-! Continuity of unnormalized conditional entropy with a constant
depending on pointwise support size rather than the history alphabet. -/
noncomputable section
namespace Response.ERLower.Information
open Finset Real Response.ER Response.ER.Probe Response.SATGraph
open scoped Classical Topology

variable {X : Type} [Fintype X]

def error (a b : X → ℝ) := ∑ x, |a x - b x|

theorem smooth_upper {a b : X → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    {δ : ℝ} (pos : 0 < δ) (one : δ ≤ 1) {M : ℕ}
    (size : (univ.filter (fun x => a x ≠ 0)).card ≤ M) :
    missing a ≤ missing b + (1+|log δ|)*error a b + total a * (M*δ) := by
  let r := fun x => norm b x + δ
  have hr (x) : 0 < r x := add_pos_of_nonneg_of_pos (norm_range hb x).1 pos
  have cap (x) : |log (r x)| ≤ 1+|log δ| := by
    have low := log_le_log pos (le_add_of_nonneg_left (norm_range hb x).1)
    have high := (log_le_sub_one_of_pos (hr x)).trans (show r x - 1 ≤ 1 by
      unfold r
      linarith [(norm_range hb x).2])
    unfold r at *
    exact abs_le.mpr ⟨by linarith [neg_le_abs (log δ)],by linarith [abs_nonneg (log δ)]⟩
  have step (x) : a x * -log (r x) ≤ b x * -log (norm b x) +
      (1+|log δ|)*|a x-b x| := by
    have base : b x * -log (r x) ≤ b x * -log (norm b x) := by
      rcases (hb x).eq_or_lt with h|h
      · simp [← h]
      have ht : 0 < total b := h.trans_le (single_le_sum (fun y _ => hb y) (mem_univ x))
      exact mul_le_mul_of_nonneg_left (neg_le_neg
        (log_le_log (div_pos h ht) (le_add_of_nonneg_right pos.le))) h.le
    have e : -log (r x) * (a x-b x) ≤ (1+|log δ|)*|a x-b x| := (le_abs_self (-log (r x) * (a x-b x))).trans
      (by rw [abs_mul,abs_neg]; exact mul_le_mul_of_nonneg_right (cap x) (abs_nonneg _))
    linarith only [base,e]
  let s := univ.filter (fun x => a x ≠ 0)
  have excess : (∑ x ∈ s, r x) - 1 ≤ M*δ := by
    have h := (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun x _ _ => (norm_range hb x).1)).trans (norm_mass hb)
    unfold r
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    have hs : (s.card:ℝ) ≤ M := by exact_mod_cast size
    linarith only [h,mul_le_mul_of_nonneg_right hs pos.le]
  refine (missing_upper ha hr).trans (add_le_add ?_
    (mul_le_mul_of_nonneg_left excess (sum_nonneg fun x _ => ha x)))
  rw [missing_eq hb,error,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun x _ => step x

#print axioms smooth_upper
end Response.ERLower.Information
