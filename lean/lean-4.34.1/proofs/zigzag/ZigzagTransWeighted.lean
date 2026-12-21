module

public import ZigzagTransOccupied
@[expose] public section
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {c : ℕ} {Z : Finset (Label n (c+1))}


theorem weighted_cost (w : Wide n) (p : Placement V P H (c+1) k)
    (o : Occupancy V P (c+1)) (hh : H ⊆ Zigzag.holes Z)
    (g : Cover.Good n (c+1)) (he : expected n ((c+1)+1) ≤ expected n (c+1)) :
    weighted V P H (fun σ => cost Z (rename σ.symm P)) ≤
      costRate Z * rawMass V P H (c+1) := by
  let M := rawMass V P H (c+1)
  let L := (n:ℝ)^(-0.9:ℝ)
  let R := (n:ℝ)^(-1.7:ℝ)
  have hm : 0 ≤ M := by unfold M rawMass; positivity
  have hl : 0 ≤ L := by unfold L; positivity
  unfold weighted
  refine (sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left
    (cost_local (Slots.legal σ.symm p.part) hh) (show 0 ≤ weight H P σ by unfold weight; positivity))).trans ?_
  simp only [mul_sum,mul_add,mul_left_comm (weight _ _ _) (payOne _ _),mul_left_comm (weight _ _ _) (fair _)]
  rw [sum_comm]
  refine le_trans (b := ∑ s, (payOne Z s * (M*L) + fair (c+1)*(M*R))) ?_ ?_
  · apply sum_le_sum
    intro s _
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    obtain ⟨a,b⟩ := charge_weight w p o s
    exact add_le_add (mul_le_mul_of_nonneg_left a (add_nonneg (row_nn _ _)
      (mul_nonneg (by norm_num) (dirty_nn _ _)))) (mul_le_mul_of_nonneg_left b (fair_pos _).le)
  rw [sum_add_distrib,← sum_mul,← sum_mul,all_fair]
  refine (add_le_add (mul_le_mul_of_nonneg_right (pay_sum g he Z) (mul_nonneg hm hl)) le_rfl).trans_eq ?_
  unfold costRate M L R
  ring

def costBound (n b : ℕ) := ((expected n b + (n:ℝ)^(0.7:ℝ))*Cover.subtotal n b 2 0 +
  2*(n:ℝ)^(0.7:ℝ))*(n:ℝ)^(-0.9:ℝ) + expected n b*(n:ℝ)^(-1.7:ℝ)

theorem cost_rate {u a : ℕ → ℕ} (h : Peak u a (4/3)) :
    OrderAt u (fun i => costBound (u i) (a i)) (-0.2) := by
  have x := OrderAt.base h.large
  have d := x.power 0.7
  have s := Cover.subtotal_rate h (by decide : 2 ≤ 3) (le_refl 0)
  have c := OrderAt.fixed h.large (by norm_num : (0:ℝ) < 2)
  have r := ((((h.amount.add d h.large).mul s).add (c.mul d) h.large).mul
    (x.power (-0.9))).add (h.amount.mul (x.power (-1.7))) h.large
  convert r using 1 <;> first | rfl | norm_num [max_def]

theorem cost_le_bound (hs : 0 ≤ Cover.subtotal n b 2 0)
    (hd : dirt Y ≤ (n:ℝ)^(0.7:ℝ)) : costRate Y ≤ costBound n b := by
  unfold costRate costBound
  gcongr

#print axioms weighted_cost

end Response.Zigzag.Replica.FibreRepair.Transition
end
