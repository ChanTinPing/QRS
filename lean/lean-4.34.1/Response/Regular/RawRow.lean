module

public import Response.Regular.SoftCorrection
public import Response.Regular.BudgetEntropy
public import Response.Regular.RowError
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {B : Type*} [Fintype B] {H J M : B → B → ℝ}
variable {t : ℝ} {μ : B → ℝ} {rare : B → Bool}

def rawRow (M H J : B → B → ℝ) (μ : B → ℝ) (rare : B → Bool) (a b : B) :=
  J a b * μ b * budgetTest M H J μ rare a b

theorem raw_row (s : PortSupport H J μ) (g : PairBudget H (productTable J (out H)) M t)
    (a b : B) (pos : rare a = false → 0 < out H a) :
    rawRow M H J μ rare a b = if rare a then J a b * out H b else M a b / out H a := by
  unfold rawRow
  cases v : rare a with
  | true =>
    simp only [budgetTest,v,↓reduceIte]
    have h := s.mp b
    field_simp
  | false =>
    simp only [↓reduceIte,Bool.false_eq_true]
    rw [eq_div_iff (pos v).ne',← show replaced M (productTable J (out H)) rare a b = M a b
      by simp [replaced,v],← budget_scaled s g]
    unfold edgeFactor
    ring

theorem restricted_correction (S : Finset B) (x y m : B → ℝ) {ε : ℝ}
    (he : 0 ≤ ε) (hy : ∀ b, 0 ≤ y b)
    (h : ∀ b, |m b-y b| ≤ 3*√(y b)*|√(x b)-√(y b)| + 2*ε*(√(x b)-√(y b))^2) :
    (∑ b ∈ S, |m b-y b|) ≤ 3*√(∑ b ∈ S, y b)*√(distSq x y) + 2*ε*distSq x y := by
  have sub : ∑ b ∈ S, (√(x b)-√(y b))^2 ≤ distSq x y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq S (fun b => √(y b)) (fun b => |√(x b)-√(y b)|)
  simp only [sq_abs,sq_sqrt (hy _)] at cs
  have hh := le_trans (le_abs_self _) (Real.sqrt_sq_eq_abs _ ▸
    (Real.sqrt_le_sqrt (cs.trans (mul_le_mul_of_nonneg_left sub
      (Finset.sum_nonneg fun b _ => hy b)))))
  rw [sqrt_mul (Finset.sum_nonneg fun b _ => hy b)] at hh
  refine (Finset.sum_le_sum fun b _ => h b).trans ?_
  simp only [Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sub he) (by norm_num))

end Response.Regular
