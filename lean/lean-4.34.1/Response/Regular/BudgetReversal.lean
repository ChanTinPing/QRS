module

public import Response.Regular.BudgetScale
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {B : Type*} [Fintype B] {H J M : B → B → ℝ}
variable {t : ℝ} {μ : B → ℝ} {rare : B → Bool}

theorem budget_norm_pos (s : PortSupport H J μ)
    (g : PairBudget H (productTable J (out H)) M t)
    (ordinary : ∀ a, rare a = false → 0 < out H a)
    (avail : ∀ a, ∃ b, 0 < out H b ∧ 0 < J a b)
    (a : B) : 0 < budgetNorm M H J μ rare a := by
  refine Finset.sum_pos' (fun b _ =>
    mul_nonneg (mul_nonneg (s.jp a b) (s.mp b).le) (budget_nonneg s g a b)) ?_
  cases e : rare a with
  | true =>
    obtain ⟨b,v,p⟩ := avail a
    exact ⟨b,Finset.mem_univ _,mul_pos (mul_pos p (s.mp b))
      (by simpa [budgetTest,e] using div_pos v (s.mp b))⟩
  | false =>
    obtain ⟨b,m,l⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => s.hx a j)).mp (ordinary a e)
    exact ⟨b,m,mul_pos (mul_pos (lt_of_lt_of_le (by norm_num) (s.floor a b l)) (s.mp b))
      (budget_positive s g l)⟩

theorem budget_reversal (s : PortSupport H J μ) (ht : 0 ≤ t)
    (g : PairBudget H (productTable J (out H)) M t)
    {a b : B} (h : 0 < H a b) :
    let e := fun i => defect 4 (out H i) (rare i)
    let T := budgetTest M H J μ rare
    H a b / productTable J μ a b ≤ T a b * T b a * exp (e a + e b) := by
  intro e T
  have w := product_domination s.hx s.sym s.jp s.floor
  have u := h.trans_le (out_bound s.hx _ _)
  have v : 0 < out H b := h.trans_le ((s.sym a b).trans_le (out_bound s.hx _ _))
  have p := replacement_entry (rare:=rare) ht g a b u (w a b)
  have q := replacement_entry (rare:=rare) ht g b a v (w b a)
  rw [← budget_scaled s g] at p q
  have m := (g.balance a b).trans (mul_le_mul p q (g.nonneg _ _) ((g.nonneg _ _).trans p))
  have jp : 0 < J a b := lt_of_lt_of_le (by norm_num) (s.floor a b h)
  have y : 0 < productTable J (out H) a b := mul_pos jp (mul_pos u v)
  have r : 0 < productTable J μ a b := mul_pos jp (mul_pos (s.mp a) (s.mp b))
  rw [div_le_iff₀ r]
  apply le_of_mul_le_mul_right _ y
  refine m.trans_eq ?_
  change edgeFactor J H μ a b * T a b * exp (e a) *
    (edgeFactor J H μ b a * T b a * exp (e b)) = _
  rw [exp_add,show T a b * T b a * (exp (e a)*exp (e b)) * productTable J μ a b *
      productTable J (out H) a b =
      T a b * T b a * (exp (e a)*exp (e b)) *
      (productTable J (out H) a b * productTable J μ a b) by ring,
      ← edge_factorization s.js]
  ring

end Response.Regular
