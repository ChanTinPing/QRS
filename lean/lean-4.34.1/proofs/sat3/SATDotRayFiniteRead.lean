module

public import SATDotRayGeometric
@[expose] public section
open Response.SATSign.Middle.NorthFinite
noncomputable section
namespace Response.SATModel.Field.Mesh.Ray
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology ENNReal
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

theorem signed_append (a b : List Entry) (k : ℕ) :
    signed (a ++ b) k = signed a k + signed b k := by
  induction a with
  | nil => simp [signed]
  | cons x xs ih => rw [List.cons_append,signed,ih,signed,add_assoc]

theorem signed_pos (l : Table) (k : ℕ) :
    signed (l.map from84) k =
      (pack l).total (fun p => (1-(position p.1).val)^k) / 10^18 := by
  change _ = Batch.sumReal _ _ l / _
  induction l with
  | nil => simp [signed,Batch.sumReal]
  | cons x xs ih =>
    rw [List.map_cons,signed,Batch.sumReal,add_div,ih]
    congr 1
    have he : root (from84 x) = 1 - (position x.1).val := by
      simp only [root,from84,position,Nat.cast_sub (Nat.pow_le_pow_left (show 31 ≤ 32 by decide) x.1),
        Nat.cast_pow,Nat.cast_ofNat,div_pow,sub_div,div_self (by positivity : (32:ℝ)^x.1 ≠ 0)]
    rw [mon,he]
    simp only [from84,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    ring

theorem signed_sum (l : Table) (k : ℕ) :
    signed (l.map from62) k = (l.map fun p => mon (from62 p) k).sum := by
  induction l with
  | nil => simp [signed]
  | cons p ps ih => rw [List.map_cons,signed,List.map_cons,List.sum_cons,ih]

def sharp (k : ℕ) : ℝ :=
  ∑ a : Fin 62, ((Arms.raw a).2:ℝ)/Arms.scale * Arms.left a ^ k

theorem signed_neg (k : ℕ) : signed (Arms.rows.map from62) k = - sharp k := by
  have hz : List.ofFn Arms.raw = Arms.rows := List.ofFn_get Arms.rows
  rw [signed_sum,←hz,List.map_ofFn,Fin.sum_ofFn,sharp,←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  change mon (from62 (Arms.raw i)) k = _
  have ha : root (from62 (Arms.raw i)) = Arms.left i := rfl
  rw [mon,ha]
  simp only [from62,Int.cast_neg,Int.cast_natCast,Arms.scale,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem signed_eq (k : ℕ) : signed mixture k = hit surrogate k - sharp k := by
  rw [mixture,signed_append,signed_pos,signed_neg,hit,surrogate,law_eval,small_mass,
    Nat.cast_pow,Nat.cast_ofNat,sub_eq_add_neg]

theorem sharp_sq (n : ℕ) :
    ∑ j ∈ range n, (hit surrogate (j+1)-sharp (j+1))^2 ≤ (0.000000057:ℝ)^2 := by
  simp only [←signed_eq]
  have h := finitePrice (n+1)
  rw [sum_range_succ'] at h
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans h

#print axioms sharp_sq
end Response.SATModel.Field.Mesh.Ray
