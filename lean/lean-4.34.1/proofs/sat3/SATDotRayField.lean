module

public import SATDotRayPair
public import SATDotRayBudget
public import SATDotRayTruth
@[expose] public section
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Race
open Response.SATSign.Schur (binMass binMass_nonneg binTest)
open Response.SAT.Reflection.Ray
open Response.SATModel.Field.Mesh.Ray (point point_pos coin coin_nn pin pin_eval)
open Response.SAT
open Markov.Schur
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
abbrev ix := ℕ × ℕ
def draw (p : ℝ) (i a : ix) :=
  binMass p (i.1+2) (a.1+2) * binMass p i.2 a.2
def field (i a : ix) := ∑ z, coin z * draw (point z).val i a

theorem pair_price (x : Arms.Idx) (n : ℕ) (a b : ix) :
    (∑ i ∈ Markov.Schur.grid n, Observation.coeff i.1 *
      draw (point x.2).val i a * draw (point x.1).val i b) ≤
    Observation.coeff a.1 * I (Arms.u x) (Arms.v x) (1-Arms.u x-Arms.v x) (a.1+2) (b.1+2) *
      D (Arms.u x) (Arms.v x) (1-Arms.u x-Arms.v x) a.2 b.2 := by
  let p := (point x.2).val
  let q := (point x.1).val
  have h := fixed_pair x
  let f := fun i => Observation.coeff i * binMass p (i+2) (a.1+2) * binMass q (i+2) (b.1+2)
  have hf : 0 ≤ ∑ i ∈ range n, f i :=
    sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by unfold Observation.coeff; positivity)
      (binMass_nonneg h.hp h.hp' _ _)) (binMass_nonneg h.hq h.hq' _ _)
  have hg : 0 ≤ col n p q a.2 b.2 :=
    sum_nonneg fun i _ => mul_nonneg (binMass_nonneg h.hp h.hp' _ _) (binMass_nonneg h.hq h.hq' _ _)
  have he : (∑ i ∈ Markov.Schur.grid n, Observation.coeff i.1 *
      draw p i a * draw q i b) = (∑ i ∈ range n, f i) * col n p q a.2 b.2 := by
    rw [Markov.Schur.grid,sum_product,col,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp only [f,draw]
    ring
  rw [he]
  have hx := square_cap h n a.1 b.1
  refine (mul_le_mul_of_nonneg_right hx hg).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (col_cap h n a.2 b.2)
    (nonneg_of_mul_nonneg_left (hf.trans hx) h.hw)

theorem field_pair (i a b : ix) :
    field i a * field i b = ∑ x : Arms.Idx, Arms.w x *
      (draw (point x.2).val i a * draw (point x.1).val i b) := by
  rw [field,field,Fintype.sum_prod_type,sum_mul,sum_comm (f:=fun x y =>
    Arms.w (x,y) * (draw (point y).val i a * draw (point x).val i b))]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [←pair_coin]
  dsimp only
  ring

theorem aggregate (n : ℕ) (a b : ix) :
    (∑ i ∈ Markov.Schur.grid n, Observation.coeff i.1 * (field i a * field i b)) ≤
    Observation.coeff a.1 * Markov.Schur.pos a b := by
  simp_rw [field_pair,mul_sum]
  rw [sum_comm,Markov.Schur.pos,branch,mul_sum]
  apply sum_le_sum
  intro x _
  simp_rw [mul_left_comm (Observation.coeff _) (Arms.w x),←mul_assoc (Observation.coeff _)]
  rw [←mul_sum]
  convert mul_le_mul_of_nonneg_left (pair_price x n a b) (Arms.w_nonneg x) using 1
  unfold I D
  ring

#print axioms aggregate
end Response.SATSign.Middle.NorthFinite.Atom.Race
