module

public import Response.Regular.BudgetReversal
public import Response.Regular.FirstCancellation
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {B Ω : Type*} [Fintype B] [Fintype Ω] [DecidableEq B] {d : ℕ}
variable {t τ u : ℝ} {H J M : B → B → ℝ} {μ : B → ℝ} {rare : B → Bool}

def budgetFactor (M H J : B → B → ℝ) (μ : B → ℝ) (rare : B → Bool) (a b : B) :=
  budgetTest M H J μ rare a b / budgetNorm M H J μ rare a

def budgetLocal (c : Ω → B) (ports : Ω → Fin d → B × B) (ρ : Ω → ℝ)
    (M H J : B → B → ℝ) (μ : B → ℝ) (rare : B → Bool) (b : B) :=
  positiveRatio (fiber c (fun x => ρ x * ∏ i,
    budgetFactor M H J μ rare (ports x i).1 (ports x i).2) b) (fiber c ρ b)

theorem budget_entropy (c : Ω → B) {ν ρ : Ω → ℝ} {ports : Ω → Fin d → B × B}
    (s : PortSupport H J μ) (ht : 0 ≤ t) (hτ : 0 < τ) (hu : 0 < u)
    (small : 4*τ ≤ u) (hm : ∀ a, u ≤ μ a)
    (cap : ∀ a b, J a b ≤ 2) (he : ∀ a, rare a = true → out H a ≤ τ)
    (g : PairBudget H (productTable J (out H)) M t)
    (hz : ∀ a, 0 < budgetNorm M H J μ rare a)
    (law : PortLaw ν ports H) (hp : ∀ ω, 0 ≤ ν ω) (hq : ∀ ω, 0 < ρ ω)
    (ref : ∀ b, 0 < fiber c ρ b)
    (np : ∑ ω, ν ω = 1) (hd : 0 < (d:ℝ)) :
    (d:ℝ)/2 * (∑ a, ∑ b, H a b * log (H a b / productTable J μ a b)) -
      (∑ x, ν x * log (ν x / ρ x)) ≤
    -(∑ b, fiber c ν b * log (fiber c ν b / fiber c ρ b)) +
    d * ((massForm J (out H)-1)/2 - t/6*gapEnergy H J +
      rarePenalty u τ * (∑ a, cost (out H a) (μ a))) +
      (∑ b, fiber c ν b * log (budgetLocal c ports ρ M H J μ rare b)) := by
  let e := fun a => defect 4 (out H a) (rare a)
  have k := directional_bound c (G:=budgetLocal c ports ρ M H J μ rare)
    (R:=productTable J μ) (T:=budgetTest M H J μ rare) (e:=fun a b => e a+e b)
    law s.sym s.hx (fun a b h => ⟨mul_pos (lt_of_lt_of_le (by norm_num) (s.floor a b h))
      (mul_pos (s.mp a) (s.mp b)),budget_positive s g h⟩)
    (fun _ _ h => budget_reversal s ht g h) hp (fun x => (hq x).le)
    (budget_nonneg s g) hz
    (fun x h => ⟨hq _,fun i => budget_positive s g (used_entry law hp hd h i)⟩)
    ref (fun a => (positive_ratio (ref a)).1) (fun a => (positive_ratio (ref a)).2)
  have n := table_unit law hd np
  have j := replacement_budget hτ hu small g μ _ s.hx s.sym n he
    (product_row_cap s.hx n cap) hm hz (budget_scale s g)
  have a := mul_le_mul_of_nonneg_left j hd.le
  dsimp only [e,gapEnergy,massForm,productTable,out] at *
  linarith only [a,k]

end Response.Regular
