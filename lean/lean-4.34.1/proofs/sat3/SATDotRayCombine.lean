module

public import SATDotRayUnweight
public import SATDotRayFiniteRead
@[expose] public section
noncomputable section
namespace Response.SATModel.Field.Mesh.Ray
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology ENNReal
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000


theorem sum_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f g : ℕ → ℝ} {n : ℕ}
    (hf : (∑ i ∈ range n, f i ^ 2) ≤ a^2)
    (hg : (∑ i ∈ range n, g i ^ 2) ≤ b^2) :
    (∑ i ∈ range n, (f i + g i)^2) ≤ (a+b)^2 := by
  have hx := sum_nonneg (s:=range n) (fun i _ => sq_nonneg (b*f i-a*g i))
  have he : a*b*(∑ i ∈ range n, (f i+g i)^2) + (∑ i ∈ range n, (b*f i-a*g i)^2) =
      (a+b)*(b*(∑ i ∈ range n, f i^2) + a*(∑ i ∈ range n, g i^2)) := by
    simp only [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hy := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hf hb.le)
    (mul_le_mul_of_nonneg_left hg ha.le)) (add_pos ha hb).le
  apply (mul_le_mul_iff_right₀ (mul_pos ha hb)).mp
  linarith only [he,hx,hy]

theorem direct_sq (n : ℕ) :
    ∑ j ∈ range n, (hit (arm central trial) (j+1)-sharp (j+1))^2 ≤ (0.000000073:ℝ)^2 := by
  have h := sum_two (f:=fun j => hit (arm central trial) (j+1)-hit surrogate (j+1))
    (g:=fun j => hit surrogate (j+1)-sharp (j+1)) (a:=0.000000016) (b:=0.000000057)
    (by norm_num) (by norm_num) (grid_sq n) (sharp_sq n)
  simp only [sub_add_sub_cancel] at h
  exact h.trans (by norm_num)

#print axioms direct_sq
end Response.SATModel.Field.Mesh.Ray
