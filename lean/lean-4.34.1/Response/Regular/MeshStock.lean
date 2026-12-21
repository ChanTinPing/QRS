module

public import Response.Regular.MeshNorm
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot
open scoped Matrix Classical
noncomputable section
namespace Response.Regular.Mesh
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n r : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

def stock (H : A → A → ℝ) (d : ℕ) :=
  ∏ i : Dir H, ((d:ℝ) * H (edge H i).1 (edge H i).2)

theorem stock_pos (H : A → A → ℝ) (n : ℕ) : 0 < stock H (n+1) :=
  prod_pos fun i _ => mul_pos (by positivity) (edge_wt H i)

theorem normalize_weights (H : A → A → ℝ) (n : ℕ) :
    2^Fintype.card (Option (Dir H)) * (∏ i, weights H (n+1) i)^2 *
      stock H (n+1) = 2 := by
  rw [Fintype.prod_option,weights,one_mul,Fintype.card_option,pow_succ,mul_comm _ (2:ℝ)]
  simp only [mul_assoc]
  refine (congrArg ((2:ℝ)*·) ?_).trans (mul_one _)
  rw [← card_univ,← prod_const,stock,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  have h := edge_wt H i
  rw [weights,unit,inv_pow,sq_sqrt (by positivity)]
  field_simp

theorem stock_product (H : A → A → ℝ) (n : ℕ) :
    (∏ b ∈ active H, √(2*π)*√(((n+1:ℕ):ℝ)*H (rep b).1 (rep b).2))^2 =
      (2*π)^(active H).card * stock H (n+1) := by
  rw [← prod_pow,← prod_const]
  unfold stock
  rw [← prod_attach (active H),← prod_attach (active H)]
  simp only [← Finset.univ_eq_attach]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h := edge_wt H i
  change (√(2*π)*√(((n+1:ℕ):ℝ)*H (edge H i).1 (edge H i).2))^2 = _
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]

end Response.Regular.Mesh
