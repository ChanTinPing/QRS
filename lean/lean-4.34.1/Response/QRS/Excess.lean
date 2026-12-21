module

public import Mathlib.Basic.NNReal.Basic
public import Response.QRS.Coarse
@[expose] public section
open NNReal Finset
noncomputable section
namespace Response.QRS
variable {E : Type} [Fintype E]

/-- Largest excess surviving mass, allowing arbitrary single-output tests. -/
def excess (u v : Mass E) := ∑ e, max ((u e:ℝ)-v e) 0

def test (u : Mass E) (f : E → ℝ≥0) : ℝ := ∑ e, (u e:ℝ)*f e

theorem excess_iff (u v : Mass E) (ε : ℝ) :
    excess u v ≤ ε ↔ ∀ f : E → ℝ≥0, (∀ e, f e ≤ 1) → test u f - test v f ≤ ε := by
  constructor
  · intro h f hf
    apply le_trans _ h
    unfold excess test
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro e _
    rw [← sub_mul]
    have hl : (f e:ℝ) ≤ 1 := by exact_mod_cast hf e
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (f e).coe_nonneg).trans
      (mul_le_of_le_one_right (le_max_right _ _) hl)
  intro h
  let f (e : E) : ℝ≥0 := if v e ≤ u e then 1 else 0
  have he := h f (fun e => by unfold f; split <;> simp)
  unfold test at he
  rw [← sum_sub_distrib] at he
  refine le_trans (le_of_eq ?_) he
  apply sum_congr rfl
  intro e _
  rw [← sub_mul]
  unfold f
  split
  · rename_i h
    rw [max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
    simp
  rename_i h
  rw [max_eq_right (sub_nonpos.mpr (by exact_mod_cast (not_le.mp h).le))]
  simp

/-- Summing over the same coarse records after a substochastic response
cannot increase the unnormalized one-sided error. -/
theorem excess_push {B : Type} [Fintype B] (u v : Mass E) (K : E → B → ℝ≥0)
    (h : ∀ e, massTotal (K e) ≤ 1) :
    excess (fun b => ∑ e, u e*K e b) (fun b => ∑ e, v e*K e b) ≤ excess u v := by
  apply (excess_iff _ _ _).mpr
  intro f hf
  let g (e : E) := ∑ b, K e b * f b
  have hg (e : E) : g e ≤ 1 := le_trans (sum_le_sum
    (fun b _ => mul_le_of_le_one_right zero_le (hf b))) (h e)
  have he (x : Mass E) : test (fun b => ∑ e, x e*K e b) f = test x g := by
    unfold test g
    push_cast
    simp only [sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [he,he]
  exact (excess_iff u v _).mp le_rfl g hg
end Response.QRS
#print axioms Response.QRS.excess_iff
#print axioms Response.QRS.excess_push
