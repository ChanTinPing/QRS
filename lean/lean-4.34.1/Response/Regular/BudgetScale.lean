module

public import Response.Regular.PairBudget
public import Response.Regular.TestNormal
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {B : Type*} [Fintype B] {H J M : B → B → ℝ}
variable {t : ℝ} {μ : B → ℝ} {rare : B → Bool}

def budgetTest (M H J : B → B → ℝ) (μ : B → ℝ) (rare : B → Bool) (a b : B) :=
  if rare a then out H b / μ b else M a b / edgeFactor J H μ a b

def budgetNorm (M H J : B → B → ℝ) (μ : B → ℝ) (rare : B → Bool) (a : B) :=
  ∑ b, J a b * μ b * budgetTest M H J μ rare a b

structure PortSupport (H J : B → B → ℝ) (μ : B → ℝ) : Prop where
  hx : ∀ a b, 0 ≤ H a b
  sym : ∀ a b, H a b = H b a
  jp : ∀ a b, 0 ≤ J a b
  js : ∀ a b, J a b = J b a
  floor : ∀ a b, 0 < H a b → 1/4 ≤ J a b
  mp : ∀ a, 0 < μ a

theorem factor_pos (s : PortSupport H J μ) {a b : B} (h : 0 < H a b) :
    0 < edgeFactor J H μ a b :=
  mul_pos (lt_of_lt_of_le (by norm_num) (s.floor a b h))
    (mul_pos (h.trans_le (out_bound s.hx _ _)) (s.mp b))

theorem budget_nonneg (s : PortSupport H J μ)
    (g : PairBudget H (productTable J (out H)) M t) (a b : B) :
    0 ≤ budgetTest M H J μ rare a b := by
  unfold budgetTest
  split
  · exact div_nonneg (out_nn s.hx b) (s.mp b).le
  · exact div_nonneg (g.nonneg _ _) (mul_nonneg (s.jp _ _) (mul_nonneg (out_nn s.hx _) (s.mp _).le))

theorem budget_positive (s : PortSupport H J μ)
    (g : PairBudget H (productTable J (out H)) M t)
    {a b : B} (h : 0 < H a b) : 0 < budgetTest M H J μ rare a b := by
  have u := h.trans_le (out_bound s.hx _ _)
  have v := h.trans_le ((s.sym a b).trans_le (out_bound s.hx _ _))
  unfold budgetTest
  split
  · exact div_pos v (s.mp b)
  · have p : 0 < productTable J (out H) a b :=
      mul_pos (lt_of_lt_of_le (by norm_num) (s.floor a b h)) (mul_pos u v)
    exact div_pos (pos_of_mul_pos_left ((mul_pos h p).trans_le (g.balance a b))
      (g.nonneg _ _)) (factor_pos s h)

theorem budget_scaled (s : PortSupport H J μ) (g : PairBudget H (productTable J (out H)) M t) (a b : B) :
    edgeFactor J H μ a b * budgetTest M H J μ rare a b =
      replaced M (productTable J (out H)) rare a b := by
  have u := s.mp b
  unfold budgetTest replaced
  split
  · unfold edgeFactor productTable
    field_simp
  · by_cases f : edgeFactor J H μ a b = 0
    · have z : H a b = 0 := le_antisymm (le_of_not_gt fun h => (factor_pos s h).ne' f) (s.hx a b)
      have w : productTable J (out H) a b = 0 := by
        unfold edgeFactor at f
        rw [← mul_assoc] at f
        unfold productTable
        rw [← mul_assoc,(mul_eq_zero.mp f).resolve_right u.ne',zero_mul]
      rw [f,zero_mul]
      refine le_antisymm (g.nonneg a b) ?_
      have l := g.gain a b
      rw [z,w] at l
      simp only [sqrt_zero,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at l
      linarith only [l,g.nonneg b a]
    · exact mul_div_cancel₀ _ f

theorem budget_scale (s : PortSupport H J μ) (g : PairBudget H (productTable J (out H)) M t) (a : B) :
    out H a * budgetNorm M H J μ rare a =
      ∑ b, replaced M (productTable J (out H)) rare a b := by
  unfold budgetNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← budget_scaled s g]
  unfold edgeFactor; ring

end Response.Regular
