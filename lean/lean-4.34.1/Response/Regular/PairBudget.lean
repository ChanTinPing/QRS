module

public import Response.Regular.LowCriterion
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

/-- Conditions on opposite masses before the low-frequency row replacement.
No formula for the entries is required. -/
structure PairBudget {B : Type*} (H W M : B → B → ℝ) (t : ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ M a b
  balance : ∀ a b, H a b * W a b ≤ M a b * M b a
  gain : ∀ a b, M a b + M b a + t/3 * (√(H a b)-√(W a b))^2 ≤ H a b + W a b

def replaced {B : Type*} (M W : B → B → ℝ) (rare : B → Bool) (a b : B) :=
  if rare a then W a b else M a b

variable {B : Type*} [Fintype B] {M W H : B → B → ℝ} {rare : B → Bool} {t τ u : ℝ}

theorem replacement_budget (hτ : 0 < τ)
    (hu : 0 < u) (small : 4*τ ≤ u)
    (budget : PairBudget H W M t)
    (μ Z : B → ℝ)
    (hx : ∀ a b, 0 ≤ H a b) (sx : ∀ a b, H a b = H b a)
    (unit : ∑ a, ∑ b, H a b = 1)
    (he : ∀ a, rare a = true → out H a ≤ τ)
    (cap : ∀ a, (∑ b, W a b) ≤ 2 * out H a)
    (hm : ∀ a, u ≤ μ a) (hz : ∀ a, 0 < Z a)
    (norm : ∀ a, out H a * Z a = ∑ b, replaced M W rare a b) :
    let e := fun a => defect 4 (out H a) (rare a)
    (∑ a, out H a * log (Z a)) + (∑ a, ∑ b, H a b * (e a + e b))/2 ≤
      ((∑ a, ∑ b, W a b) - 1)/2 -
      t/6 * (∑ a, ∑ b, (√(H a b) - √(W a b))^2) +
      rarePenalty u τ * (∑ a, cost (out H a) (μ a)) := by
  intro e
  have row (a) : out H a * log (Z a) ≤
      (∑ b, M a b) - out H a + (if rare a then (1:ℝ) else 0) * (2*τ) := by
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (hz a)) (out_nn hx a)
    rw [mul_sub,mul_one,norm] at h
    cases g : rare a
    · simpa [replaced,g] using h
    · simp only [replaced,g,ite_true] at h
      simp only [ite_true,one_mul]
      linarith only [h,cap a,he a g,Finset.sum_nonneg (s:=Finset.univ)
        (fun b _ => budget.nonneg a b)]
  have s := Finset.sum_le_sum (s:=Finset.univ) fun a _ => row a
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    show (∑ a, out H a) = 1 from unit] at s
  have g := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun b _ => budget.gain a b))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,unit] at g
  rw [Finset.sum_comm (f := fun a b => M b a)] at g
  have b := defect_sum H sx hx rare (by norm_num : (0:ℝ) ≤ 4) hτ he
  have h := rare_number (out H) μ rare hu small (out_nn hx) hm he
  have l : 0 ≤ log (1+4/τ) := log_nonneg (le_add_of_nonneg_right (by positivity))
  have v := mul_le_mul_of_nonneg_right h (show 0 ≤ τ*(2+1+log (1+4/τ)) by positivity)
  dsimp only [e,out,rarePenalty] at *
  linarith only [s,g,b,v]

omit [Fintype B] in
theorem replacement_entry (ht : 0 ≤ t) (budget : PairBudget H W M t)
    (a b : B) {r : ℝ} (hr : 0 < r) (dom : r*H a b ≤ 4*W a b) :
    M a b ≤ replaced M W rare a b * exp (defect 4 r (rare a)) := by
  unfold replaced defect
  split
  · rw [exp_log (by positivity)]
    have h : H a b ≤ W a b*(4/r) := by
      rw [← mul_div_assoc,le_div_iff₀ hr]
      linarith only [dom]
    linarith only [h,budget.gain a b,budget.nonneg b a,
      mul_nonneg (show 0 ≤ t/3 by positivity) (sq_nonneg (√(H a b)-√(W a b)))]
  · simp

end Response.Regular
