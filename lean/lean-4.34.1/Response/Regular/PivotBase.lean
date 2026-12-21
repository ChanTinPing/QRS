module

public import Response.Regular.PivotTally
@[expose] public section

open Finset Filter Topology Real
noncomputable section
namespace Response.Regular.Pivot

variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {d : ℕ}

structure Base (f : X → Fin d → A × A) (p : X → ℝ) (H : A → A → ℝ)
    (L : A → ℝ) (z q : ℝ) : Prop where
  hd : 0 < d
  pos : ∀ x, 0 < p x
  norm : ∑ x, p x = 1
  law : PortLaw p f H
  word : ∀ x, log (p x) = (∑ i, L (f x i).2) - z
  edge : ∀ a b, H a b ≠ 0 → log (H a b) = L a + L b - q

variable {f : X → Fin d → A × A} {p : X → ℝ} {H : A → A → ℝ}
    {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

include g

theorem cost_difference (l : X → ℝ) (u : A × A → ℝ)
    (norm : ∑ x, l x = 1) (law : PortLaw l f (fun a b => u (a,b)))
    (sym : ∀ a b, u (a,b) = u (b,a)) :
    Low.ent l - d/2 * Low.ent u - (z - d/2*q) =
      -(∑ x, cost (l x) (p x)) + d/2 * ∑ a, cost (u a) (H a.1 a.2) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast g.hd
  have w := Low.split_cost _ _ _ norm g.norm (fun x _ => ⟨(g.pos x).ne',g.word x⟩)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,norm,one_mul] at w
  rw [law (fun _ b => L b)] at w
  have m : ∑ a, u a = 1 := by rw [Fintype.sum_prod_type]; exact table_unit law hd norm
  have h : (∑ a : A × A, H a.1 a.2) = 1 := by
    rw [Fintype.sum_prod_type]
    exact table_unit g.law hd g.norm
  have supp (a : A × A) (ha : u a ≠ 0) : H a.1 a.2 ≠ 0 :=
    fun r => ha (table_support law g.law g.pos hd r)
  have e := Low.split_cost u (fun a => H a.1 a.2) (fun a => L a.1 + L a.2 - q) m h
    (fun a ha => ⟨supp a ha,g.edge _ _ (supp a ha)⟩)
  have sw : (∑ a, ∑ b, u (a,b) * L a) = ∑ a, ∑ b, u (a,b) * L b := by
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => congrArg (· * _) (sym a b)
  conv at e => rhs; rhs; rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type] at m
  simp only [mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,sw] at e
  simp only [← sum_mul,m,one_mul] at e
  rw [w,e]
  ring

end Response.Regular.Pivot
