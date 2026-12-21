module

public import Response.SATModel.Packed
@[expose] public section

/-!
# Dyadic sampling and arbitrary sparse orders

For a sparse list we may ask for the numerator of one coefficient
directly. For a dyadic block first square the input with downward
rounding, then use the same binary deck. The order in the final
error bound is the original order, not the width of either block.
-/
namespace Response.SATModel.Pack

variable {α : Type} {x y e : ℝ} {q : ℕ}

theorem Below.pow (ha : Below x y e) (k : ℕ) :
    Below (x^k) (y^k) ((k:ℝ)*e) := by
  induction k with
  | zero => constructor <;> simp
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.times ha

namespace Batch
variable (A : Batch α) {u : α → ℕ} {z : α → ℝ} {d k B : ℕ}

theorem sparse (hq : 0 < q) (hm : 0 < A.mass)
    (hu : ∀ i, Below (z i) ((u i:ℝ)/q) e) (hk : k < 2^d) :
    let D := A.mass * q ^ digits d k
    let r := (A.read (fun i => draw q (u i) d k):ℝ) / (D:ℝ)
    let t := A.total (fun i => z i ^ k) / A.mass
    r ≤ t ∧ t ≤ r + (k:ℝ)*e + 2*(k:ℝ)/q := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hp : (0:ℝ) < A.mass := by exact_mod_cast hm
  have h (i : α) := ((hu i).pow k).indirect (Below.draw hq
    (show Below ((u i:ℝ)/q) ((u i:ℝ)/q) (1/(q:ℝ)) from
      ⟨(hu i).low,le_rfl,(hu i).under.trans (hu i).up,by rw [sub_self]; positivity⟩) d k hk)
  have hl := A.mono (fun i => (h i).under)
  have hr := A.mono (fun i => sub_le_iff_le_add'.mp (h i).cost)
  rw [A.add,A.constants] at hr
  simp only [div_eq_mul_inv,A.scale] at hl hr
  dsimp only
  rw [A.agree,Nat.cast_mul,Nat.cast_pow,mul_comm,←div_div]
  constructor
  · apply div_le_div_of_nonneg_right _ hp.le
    rw [div_eq_mul_inv]
    exact hl
  rw [add_assoc,← sub_le_iff_le_add',← sub_div,div_le_iff₀ hp]
  simp only [div_eq_mul_inv]
  linarith only [hr]

theorem block (hq : 0 < q) (hm : 0 < A.mass) (hb : A.mass*q^d < B)
    (hu : ∀ i, Below (z i) ((u i:ℝ)/q) e) (hk : k < 2^d) :
    let D := A.mass * q ^ digits d k
    let r := (digit B (A.packed q B d u) k:ℝ) / (D:ℝ)
    let t := A.total (fun i => z i ^ k) / A.mass
    r ≤ t ∧ t ≤ r + (k:ℝ)*e + 2*(k:ℝ)/q := by
  rw [A.digit_read hq hb (x := fun i => (u i:ℝ)/q)
    (fun i => ⟨(hu i).low,le_rfl,(hu i).under.trans (hu i).up,
      by rw [sub_self]; positivity⟩) hk]
  exact A.sparse hq hm hu hk

#print axioms sparse
#print axioms block
end Batch
end Response.SATModel.Pack
