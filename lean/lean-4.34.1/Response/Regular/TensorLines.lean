module

public import Response.Regular.LineResponse
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

theorem tensor_lines {r μ : Labels C → ℝ} (a : Labels C)
    {p q : ℝ} (hp : 0 ≤ p) (hl : p < 1) (hq : 0 ≤ q) (cap : (q/(1-p)^2)^2 ≤ 2)
    (np : ∀ b, 0 ≤ r b) (mp : ∀ b, 0 ≤ μ b)
    {u : ℝ}
    (rows : ∀ i, (∑ j, r (i,j)) = ∑ j, μ (i,j))
    (cols : ∀ j, (∑ i, r (i,j)) = ∑ i, μ (i,j))
    (rh : ∀ i, (∑ j, r (i,j)) ≤ u)
    (ch : ∀ j, (∑ i, r (i,j)) ≤ u)
    (c : Labels C → Option C) (hc : c = Prod.fst ∨ c = Prod.snd) (i : Option C) :
    let y := fun b => tensor q p a b * r b
    let P := fun b => tensor q p a b * μ b
    let S := coordLine c i
    (∑ b ∈ S, y b) ≤ 2*u ∧ (∑ b ∈ S, P b) ≤ 2*u ∧
      |∑ b ∈ S, (y b-P b)| ≤ 4 * √(∑ b, (r b-μ b)^2) := by
  intro y P S
  have e : (∑ b ∈ S, r b) = ∑ b ∈ S, μ b := by
    unfold S
    rcases hc with h|h
    · rw [h,(coord_lines _ _).1,(coord_lines _ _).1,rows]
    · rw [h,(coord_lines _ _).2,(coord_lines _ _).2,cols]
  have bound : (∑ b ∈ S, r b) ≤ u := by
    unfold S
    rcases hc with h|h
    · rw [h,(coord_lines _ _).1]; exact rh i
    · rw [h,(coord_lines _ _).2]; exact ch i
  have m (f : Labels C → ℝ) (n : ∀ b, 0 ≤ f b) (b : (∑ l ∈ S, f l) ≤ u) :
      (∑ l ∈ S, tensor q p a l * f l) ≤ 2*u := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      ((tensor_range hp hl hq a j).2.1.trans cap) (n j)
  refine ⟨m r np bound,m μ mp (e ▸ bound : (∑ b ∈ S, μ b) ≤ u),?_⟩
  unfold S y P
  rw [Fintype.sum_prod_type]
  rcases hc with h|h
  · rw [h,(coord_lines _ _).1]
    exact line_response (fun l j => r (l,j)) (fun l j => μ (l,j)) i (rows i) hp hl hq cap a.1 a.2
  · rw [h,(coord_lines _ _).2,Finset.sum_comm (f:=fun l j => (r (l,j)-μ (l,j))^2)]
    simp only [tensor,mul_comm (kernel q p a.1 _)]
    exact line_response (fun l j => r (j,l)) (fun l j => μ (j,l)) i (cols i) hp hl hq cap a.2 a.1

end Response.Regular
