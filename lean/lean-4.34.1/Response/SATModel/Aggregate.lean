module

public import Response.SATModel.Shifted
@[expose] public section

/-! # Certified averaging with separate rational spacings -/

namespace Response.SATModel.Pack
open Finset

variable {α : Type} {x : ℝ} {q u : ℕ}

theorem Below.round32 (hq : 0 < q) (ha : Below x ((u:ℝ)/q) (1/(q:ℝ))) :
    Below (x^32) (((u^32/q^31:ℕ):ℝ)/q) (33/(q:ℝ)) := by
  have h := ha.pow 32
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have ht := Below.floor hq (v:=u^32) (w:=q^31) (by positivity) (h.under.trans h.up) (by
    push_cast
    field_simp)
  exact (h.indirect ht).weaken (le_of_eq (by push_cast; ring))

theorem Below.window32 (hq : 0 < q) (ha : Below x ((u:ℝ)/q) (1/(q:ℝ))) (k : ℕ) :
    Below (x^k) (((u^(k%32)*(u^32/q^31)^(k/32):ℕ):ℝ)/((q:ℝ)^(k%32+k/32)))
      ((((k%32:ℕ):ℝ)+33*((k/32:ℕ):ℝ))/q) := by
  have h := (ha.pow (k%32)).times ((Below.round32 hq ha).pow (k/32))
  rw [← pow_mul,← pow_add,Nat.mod_add_div,div_pow,div_pow,div_mul_div_comm,← pow_add] at h
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  exact h.weaken (le_of_eq (by ring))

theorem Batch.aggregate (A : Batch α) {u : α → ℕ} {z : α → ℝ} {e : ℝ}
    (hq : 0 < q) (hm : 0 < A.mass)
    (hu : ∀ i, Below (z i) ((u i:ℝ)/q) e) :
    Below (A.total z / A.mass) ((A.read u:ℝ)/((q*A.mass:ℕ):ℝ)) e := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hp : (0:ℝ) < A.mass := by exact_mod_cast hm
  have hl := A.mono (fun i => (hu i).under)
  have htop := A.mono (fun i => (hu i).up)
  have hr := A.mono (fun i => sub_le_iff_le_add'.mp (hu i).cost)
  rw [A.constants,mul_one] at htop
  rw [A.add,A.constants] at hr
  simp only [div_eq_mul_inv,A.scale] at hl hr
  refine ⟨by positivity,?_,(div_le_one hp).mpr htop,?_⟩
  · rw [A.agree,Nat.cast_mul,←div_div,div_eq_mul_inv (A.total _)]
    exact div_le_div_of_nonneg_right hl hp.le
  rw [A.agree,Nat.cast_mul,←div_div,←sub_div,div_le_iff₀ hp,div_eq_mul_inv]
  linarith only [hr]

#print axioms Batch.aggregate
#print axioms Below.window32
end Response.SATModel.Pack
