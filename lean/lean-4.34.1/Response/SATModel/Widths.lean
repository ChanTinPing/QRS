module

public import Response.SATModel.Hull
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

open SATSign (orbitRows)
variable {P : Law} {a b c j : ℕ}

theorem truncated_down {x : ℝ} (hc : 0 < c) (hx : 0 ≤ x)
    (h : (a:ℝ) ≤ (b:ℝ) + (c:ℝ)*x) :
    (((a-b)/c:ℕ):ℝ) ≤ x := by
  by_cases h₁ : b ≤ a
  · have ht : (c:ℝ) * (((a-b)/c:ℕ):ℝ) ≤ ((a-b:ℕ):ℝ) := by
      rw [mul_comm]
      exact_mod_cast Nat.div_mul_le_self (a-b) c
    rw [Nat.cast_sub h₁] at ht
    exact (mul_le_mul_iff_right₀ (by exact_mod_cast hc : (0:ℝ)<c)).mp (by linarith only [ht,h])
  · rwa [Nat.sub_eq_zero_of_le (le_of_not_ge h₁),Nat.zero_div,Nat.cast_zero]

theorem rounded_up {x : ℝ} (hc : 0 < c) (h : (c:ℝ)*x ≤ a) :
    x ≤ ((a/c+1:ℕ):ℝ) := by
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast hc : (0:ℝ)<c)).mp
  refine h.trans ?_
  exact_mod_cast (Nat.lt_mul_div_succ a hc).le

def under (j i k : ℕ) :=
  let a := order i
  let b := order k
  if a < b ∧ j ≤ a then
    ((b-j)*left i - (a-j)*right k)/(b-a)
  else if a < b ∧ b ≤ j then
    ((j-a)*left k - (j-b)*right i)/(b-a)
  else 0

def over (j i k : ℕ) :=
  let a := order i
  let b := order k
  if a < b ∧ a ≤ j ∧ j ≤ b then
    ((b-j)*right i+(j-a)*right k)/(b-a)+1
  else 10^10

theorem lowering (hp : P ∈ Box) (j i k : ℕ) :
    (under j i k:ℝ) ≤ 10^10*moment P j := by
  have hz : 0 ≤ 10^10*moment P j := mul_nonneg (by norm_num) (moment_mem _ _).1
  unfold under
  dsimp only
  split
  next h =>
    apply truncated_down (Nat.sub_pos_of_lt h.1) hz
    rw [Nat.cast_mul,Nat.cast_mul]
    have hc := mul_le_mul_of_nonneg_left (chord P h.2 h.1.le) (show (0:ℝ)≤10^10 by norm_num)
    have ha := mul_le_mul_of_nonneg_left (anchors hp i).1 (Nat.cast_nonneg (order k-j))
    have hb := mul_le_mul_of_nonneg_left (anchors hp k).2 (Nat.cast_nonneg (order i-j))
    linarith only [hc,ha,hb]
  split
  next h =>
    apply truncated_down (Nat.sub_pos_of_lt h.1) hz
    rw [Nat.cast_mul,Nat.cast_mul]
    have hc := mul_le_mul_of_nonneg_left (chord P h.1.le h.2) (show (0:ℝ)≤10^10 by norm_num)
    have ha := mul_le_mul_of_nonneg_left (anchors hp i).2 (Nat.cast_nonneg (j-order k))
    have hb := mul_le_mul_of_nonneg_left (anchors hp k).1 (Nat.cast_nonneg (j-order i))
    linarith only [hc,ha,hb]
  rw [Nat.cast_zero]
  exact hz

theorem raising (hp : P ∈ Box) (j i k : ℕ) :
    10^10*moment P j ≤ (over j i k:ℝ) := by
  unfold over
  dsimp only
  split
  next h =>
    apply rounded_up (Nat.sub_pos_of_lt h.1)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    have hc := mul_le_mul_of_nonneg_left (chord P h.2.1 h.2.2) (show (0:ℝ)≤10^10 by norm_num)
    have ha := mul_le_mul_of_nonneg_left (anchors hp i).2 (Nat.cast_nonneg (order k-j))
    have hb := mul_le_mul_of_nonneg_left (anchors hp k).2 (Nat.cast_nonneg (j-order i))
    linarith only [hc,ha,hb]
  push_cast
  exact (mul_le_of_le_one_right (by norm_num : (0:ℝ)≤10^10) (moment_mem P j).2).trans (by norm_num)

def seek (j : ℕ) : List Row → ℕ
  | [] => 0
  | r::rs => if j ≤ r.1 then 0 else seek j rs + 1

def walls (j : ℕ) : ℕ × ℕ :=
  let k := seek j orbitRows
  if order k = j then (left k,right k) else
    (max (under j (k-2) (k-1)) (under j k (k+1)),over j (k-1) k)

theorem wall_bound (hp : P ∈ Box) (j : ℕ) :
    ((walls j).1:ℝ) ≤ 10^10*moment P j ∧ 10^10*moment P j ≤ ((walls j).2:ℝ) := by
  unfold walls
  dsimp only
  split
  next h =>
    have he := anchors hp (seek j orbitRows)
    rwa [h] at he
  simp only [Nat.cast_max]
  exact ⟨max_le (lowering hp _ _ _) (lowering hp _ _ _),raising hp _ _ _⟩

#print axioms wall_bound
end Response.SATModel.Field.Mesh
