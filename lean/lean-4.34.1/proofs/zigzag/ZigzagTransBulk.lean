module

public import ZigzagTransMaximum
@[expose] public section

/-! A scalar bound for the total cost of all larger cells,
and a uniform estimate for the quadratic repeated-column loss. -/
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

variable {Q : Finset (Block n)} {x : ℕ}

def bulk (x b : ℕ) :=
  (b:ℝ)*(64*(b:ℝ)^4/x + 2*(x:ℝ)^2/expected x (b-1)) + (x:ℝ)^2/expected x b

def chargeError (x b : ℕ) :=
  bulk x b + (2*(b:ℝ)^3/x + bulk x b) * (2*(b:ℝ)^2 + bulk x b)

theorem bulk_nn (x b : ℕ) : 0 ≤ bulk x b := by unfold bulk expected; positivity

theorem charge_column_square {I J : Type} [Fintype J] [DecidableEq J]
    (key : I → J) (C : Finset I) (a : I → ℝ) (hn : ∀ i, 0 ≤ a i) {r t : ℝ}
    (nr : 0 ≤ r) (lim : ∀ j, byColumn key C a j ≤ r) (total : ∑ i ∈ C, a i ≤ t) :
    ∑ j, (byColumn key C a j)^2/2 ≤ r*t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left total nr)
  rw [← byColumn_total key C a,mul_sum]
  apply sum_le_sum
  intro j _
  have h : 0 ≤ byColumn key C a j :=
    sum_nonneg fun _ _ => by split; exact hn _; exact le_rfl
  exact (half_le_self (sq_nonneg _)).trans (by rw [sq]; exact mul_le_mul_of_nonneg_right (lim j) h)

theorem pair_bound (hx : 0 < x) {r f : ℕ} (hr : (r:ℝ) ≤ x*(b:ℝ))
    (hf : (f:ℝ) ≤ x*(b:ℝ)) :
    2*(r:ℝ)*f/(x:ℝ)^2 ≤ 2*(b:ℝ)^2 := by
  have pos : (0:ℝ) < x := by exact_mod_cast hx
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2)) hf
      (by positivity) (by positivity)) (sq_nonneg _)).trans_eq ?_
  field_simp

theorem pair_spot (hx : 0 < x) {r f : ℕ} (hr : (r:ℝ) ≤ x*(b:ℝ))
    (hf : f ≤ b) :
    2*(r:ℝ)*(f.choose 2)/(x:ℝ)^2 ≤ 2*(b:ℝ)^3/x := by
  have pos : (0:ℝ) < x := by exact_mod_cast hx
  have h : (f.choose 2:ℝ) ≤ (b:ℝ)^2 := by
    exact_mod_cast ((Nat.choose_le_pow f 2).trans (Nat.pow_le_pow_left hf 2))
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2)) h
      (by positivity) (by positivity)) (sq_nonneg _)).trans_eq ?_
  field_simp
#print axioms pair_spot

end Response.Zigzag.Replica.FibreRepair.Transition
end
