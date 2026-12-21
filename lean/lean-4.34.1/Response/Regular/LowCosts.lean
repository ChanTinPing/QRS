module

public import Response.Regular.WordLog
@[expose] public section

open Real Finset
noncomputable section
namespace Response.Regular.Low

def ent {A : Type} [Fintype A] (l : A → ℝ) := -(∑ i, l i * log (l i))

theorem split_cost {A : Type} [Fintype A] (l μ F : A → ℝ)
    (n : ∑ i, l i = 1) (m : ∑ i, μ i = 1)
    (supp : ∀ i, l i ≠ 0 → μ i ≠ 0 ∧ log (μ i) = F i) :
    (∑ i, cost (l i) (μ i)) = -ent l - ∑ i, l i * F i := by
  have e (i) : cost (l i) (μ i) = l i*log (l i) - l i*F i - l i + μ i := by
    by_cases h : l i = 0
    · simp [cost,h]
    rw [cost,log_div h (supp i h).1,(supp i h).2,mul_sub]
  simp only [e,sum_add_distrib,sum_sub_distrib,n,m,ent,neg_neg]
  ring

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {p : ℝ} (g : FixedInput C n p)
    {ν : TwoWords C n → ℝ} {H : Labels C → Labels C → ℝ}

include g

theorem pair_cost (law : PortLaw ν wordPorts H) (norm : ∑ x, ν x = 1) :
    (∑ x, cost (ν x) (pairedLaw p x)) = -ent ν -
    ((n+1:ℕ):ℝ) * (∑ a, ∑ b, H a b * price p b) + 2 * log (Z p (Fintype.card C) (n+1)) := by
  rw [split_cost _ _ _ norm (paired_total g.star_pos) (fun i _ =>
    ⟨(positive g i).ne',pair_log g i⟩)]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,norm,one_mul]
  rw [law (fun _ b => price p b)]
  ring

theorem port_cost (law : PortLaw ν wordPorts H) (norm : ∑ x, ν x = 1)
    (sym : ∀ a b, H a b = H b a) :
    (∑ a, ∑ b, cost (H a b) (reference p a b)) =
      -ent (Function.uncurry H) - 2*(∑ a, ∑ b, H a b * price p b) +
        2*log (q p (Fintype.card C)) := by
  have d : 0 < ((n+1:ℕ):ℝ) := by positivity
  have t := table_unit law d norm
  have r := table_unit (ref_ports g) d (paired_total g.star_pos)
  have w (a : Labels C × Labels C) (h : H a.1 a.2 ≠ 0) : reference p a.1 a.2 ≠ 0 :=
    fun z => h (table_support law (ref_ports g) (positive g) d z)
  have key := split_cost (Function.uncurry H) (Function.uncurry (reference p))
    (fun a => price p a.1 + price p a.2 - 2 * log (q p (Fintype.card C)))
    (by rw [Fintype.sum_prod_type]; exact t) (by rw [Fintype.sum_prod_type]; exact r)
    (fun a h => ⟨w a h,ref_log g _ _ (w a h)⟩)
  have sw : (∑ a, ∑ b, H a b * price p a) = ∑ a, ∑ b, H a b * price p b := by
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => congrArg (· * _) (sym a b)
  conv at key => lhs; rw [Fintype.sum_prod_type]
  conv at key => rhs; rhs; rw [Fintype.sum_prod_type]
  simp only [Function.uncurry,mul_sub,mul_add,sum_add_distrib,
    sum_sub_distrib] at key
  rw [sw] at key
  simp only [← sum_mul,t,one_mul] at key
  rw [key]
  ring

end Response.Regular.Low
