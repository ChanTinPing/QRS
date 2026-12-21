module

public import Response.SATModel.MatrixRows
@[expose] public section

/-!
# A streaming table for the signed integer poles

At every order retain the first 63 coefficients. Advancing the
power is just a signed scan of one row; no binomials, rationals,
formal power series or padded convolution table appear in the code.
-/
namespace Response.SATModel.Field.Poles
open Finset

def advance (s r : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: v => (a + s*r) :: advance s (r+a) v

def table (s : ℤ) : ℕ → List ℤ
  | 0 => 1 :: List.replicate 62 0
  | n+1 => advance s 0 (table s n)

def cell (s : ℤ) (n k : ℕ) := (table s n).getD k 0

theorem advance_length (s : ℤ) (u : List ℤ) (r : ℤ) : (advance s r u).length = u.length := by
  induction u generalizing r with
  | nil => rfl
  | cons _ _ ih => simp only [advance,List.length_cons,ih]

theorem table_length (s : ℤ) (n : ℕ) : (table s n).length = 63 := by
  induction n with
  | zero => simp [table]
  | succ n ih => rw [table,advance_length,ih]

theorem advance_cell (s : ℤ) (k : ℕ) (u : List ℤ) (r : ℤ) (hk : k < u.length) :
    (advance s r u).getD k 0 =
      u.getD k 0 + s*(r + ∑ j ∈ range k, u.getD j 0) := by
  induction k generalizing u r with
  | zero =>
    cases u with
    | nil => simp at hk
    | cons => simp [advance]
  | succ k ih =>
    cases u with
    | nil => simp at hk
    | cons a v =>
      rw [advance,List.getD_cons_succ,List.getD_cons_succ,ih v (r+a) (by simpa using hk),
        sum_range_succ']
      simp only [List.getD_cons_succ,List.getD_cons_zero]
      ring

theorem table_code (s : ℤ) {u : Counts} (hu : u 0 = 1)
    (hs : ∀ k, 0 < k → u k = s) (m k : ℕ) (hk : k ≤ 62) :
    cell s m k = iter u m k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [cell,table,List.getD_cons_succ,List.getD_eq_getElem?_getD,List.getElem?_replicate]
      simp [show k < 62 by omega,iter,needle]
  | succ m ih =>
    rw [cell,table,advance_cell s k _ _ (by rw [table_length];omega),
      iter,conv,sum_range_succ,Nat.sub_self,hu,mul_one,zero_add]
    rw [show (table s m).getD k 0 = iter u m k from ih k hk,add_comm]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hjk := mem_range.mp hj
    rw [show (table s m).getD j 0 = iter u m j from ih j (by omega),
      hs (k-j) (by omega),mul_comm]

theorem cell_plus (m k : ℕ) (hk : k ≤ 62) : cell 1 m k = iter plus m k :=
  table_code 1 rfl (fun _ _ => rfl) m k hk

theorem cell_minus (m k : ℕ) (hk : k ≤ 62) : cell (-1) m k = iter minus m k :=
  table_code (-1) rfl (fun _ hj => ite_eq_right hj.ne') m k hk

#print axioms table_code
end Response.SATModel.Field.Poles
