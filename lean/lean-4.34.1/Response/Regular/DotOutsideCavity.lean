module

public import Response.Regular.DotOutsideACG
public import Response.ER.Free
@[expose] public section

/-! The cavity endpoint: repeated unaries on one vertex give exactly the
regular occupancy mass, not the Poisson degree law of the ER graph. -/

open Response.ER Finset
noncomputable section
namespace Response.Regular.DotOuter

theorem regular_vertex_identity {k : ℕ} (hk : 2 ≤ k) (a : ℝ) (d : ℕ) :
    Response.ER.Z k (List.replicate d a) = Response.Regular.Z ((1-a)/k) k d := by
  rw [Response.ER.inclusion_exclusion hk,Response.Regular.Z,hit_closed,one_sub_missedSum]
  simp [Response.ER.acgVertex,Response.ER.avoiding,mul_div_assoc]

theorem regular_pair_identity {k : ℕ} (hk : 2 ≤ k) (a : ℝ) :
    Response.ER.q k a a = Response.Regular.q ((1-a)/k) k := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  unfold Response.ER.q Response.Regular.q
  field_simp

variable {V : Type} [DecidableEq V] {k : ℕ}

def repeatedUnary (hk : 2 ≤ k) (i : V) (a : UnitInterval) (E : Ensemble V k) :
    ℕ → Ensemble V k
  | 0 => E
  | n+1 => advance (unary hk i a) (repeatedUnary hk i a E n)

theorem iter_eval (a : ℝ) (n : ℕ) (F : Response.ER.State k → ℝ) :
    ((Response.ER.step a)^[n] F) univ = eval (List.replicate n a) F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,List.replicate_succ,eval,ih]

theorem repeated_carry (hk : 2 ≤ k) {s : Finset V} {i : V} (hi : i ∉ s)
    {x : ℝ} (a : UnitInterval) (E : Ensemble V k) (F : Response.ER.State k → ℝ)
    (g : carrying E s i x F) (n : ℕ) :
    carrying (repeatedUnary hk i a E n) s i x ((Response.ER.step a.val)^[n] F) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    rw [repeatedUnary,Function.iterate_succ_apply']
    exact step_mark hk hi ih a

theorem cavity_vertex_product (hk : 2 ≤ k) {s : Finset V} {i : V} (hi : i ∉ s)
    {x : ℝ} (a : UnitInterval) (E : Ensemble V k) (g : freeAt E (insert i s) x) (d : ℕ) :
    freeAt (repeatedUnary hk i a E d) s (x * Response.Regular.Z ((1-a.val)/k) k d) := by
  rw [← regular_vertex_identity hk,Response.ER.Z,← iter_eval]
  exact end_mark hi (repeated_carry hk hi a E _ (begin_mark hi g) d)

#print axioms regular_vertex_identity
#print axioms cavity_vertex_product
end Response.Regular.DotOuter
