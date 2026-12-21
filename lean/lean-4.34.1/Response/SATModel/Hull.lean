module

public import Response.SATModel.Ready
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

open SATSign (orbitRows)

def slope (P : Law) (j : ℕ) := moment P (j+1) - moment P j

theorem convex_step (P : Law) : Monotone (slope P) := by
  apply monotone_nat_of_le_succ
  intro j
  unfold slope moment
  rw [←integral_sub (SAT.compact_int (by fun_prop)) (SAT.compact_int (by fun_prop)),
    ←integral_sub (SAT.compact_int (by fun_prop)) (SAT.compact_int (by fun_prop))]
  apply integral_mono (SAT.compact_int (by fun_prop)) (SAT.compact_int (by fun_prop))
  intro x
  dsimp only
  rw [pow_succ _ (j+1),pow_succ _ j]
  linarith only [mul_nonneg (pow_nonneg x.property.1 j) (sq_nonneg (1-x.val))]

theorem supporting (P : Law) (j i : ℕ) :
    moment P j + ((i:ℝ)-j)*slope P j ≤ moment P i := by
  rcases le_total j i with h|h
  · induction i, h using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have h := convex_step P hi
      simp only [Nat.cast_succ]
      unfold slope at h ih ⊢
      linarith only [h,ih]
  · induction h using Nat.decreasingInduction with
    | self => simp
    | of_succ i hi ih =>
      have h := convex_step P (Nat.le_of_succ_le hi)
      rw [Nat.cast_succ] at ih
      unfold slope at h ih ⊢
      linarith only [h,ih]

theorem chord (P : Law) {a b j : ℕ} (hj : a ≤ j) (hb : j ≤ b) :
    (((b-a:ℕ):ℝ)) * moment P j ≤
    ((b-j:ℕ):ℝ) * moment P a + ((j-a:ℕ):ℝ) * moment P b := by
  have hl := mul_le_mul_of_nonneg_left (supporting P j a) (Nat.cast_nonneg (b-j))
  have hr := mul_le_mul_of_nonneg_left (supporting P j b) (Nat.cast_nonneg (j-a))
  rw [Nat.cast_sub hb] at hl
  rw [Nat.cast_sub hj] at hr
  rw [Nat.cast_sub (hj.trans hb),Nat.cast_sub hb,Nat.cast_sub hj]
  linarith only [hl,hr]

def slot (k : ℕ) : Row := orbitRows.getD k (1,4291990799,4291995953)
def left (k : ℕ) := (slot k).2.1.toNat
def right (k : ℕ) := (slot k).2.2.toNat
def order (k : ℕ) := (slot k).1

theorem present (k : ℕ) : slot k ∈ orbitRows := by
  unfold slot List.getD
  by_cases h : k < orbitRows.length
  · rw [List.getElem?_eq_getElem h,Option.getD_some]
    exact List.getElem_mem _
  · rw [List.getElem?_eq_none (by omega),Option.getD_none]
    decide +kernel

theorem anchors {P : Law} (hp : P ∈ Box) (k : ℕ) :
    (left k:ℝ) ≤ 10^10*moment P (order k) ∧
      10^10*moment P (order k) ≤ (right k:ℝ) := by
  have h : ∀ r ∈ orbitRows, 0 ≤ r.2.1 ∧ 0 ≤ r.2.2 := by decide +kernel
  obtain ⟨a,b⟩ := h _ (present k)
  obtain ⟨u,v⟩ := endpoints hp (present k)
  unfold left right order
  rw [← Int.cast_natCast,← Int.cast_natCast (R:=ℝ) (slot k).2.2.toNat,
    Int.toNat_of_nonneg a,Int.toNat_of_nonneg b]
  norm_num
  exact ⟨u,v⟩

#print axioms chord
end Response.SATModel.Field.Mesh
