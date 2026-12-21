module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-! Error accumulation and exact retained-count price for the finite regular
interpolation. The tail bound and permutation semantics are separate. -/

open Finset Real
noncomputable section
namespace Response.Regular.DotOuter

theorem hybrid_accumulate (F : ℕ → ℝ) {c δ : ℝ} (hc : 1 ≤ c) (hδ : 0 ≤ δ)
    (T : ℕ) (step : ∀ j < T, F (j+1) ≤ c*F j+δ) :
    F T ≤ c^T * (F 0 + (T:ℝ)*δ) := by
  have hc0 : 0 ≤ c := by linarith
  suffices H : ∀ j ≤ T, F j ≤ c^j * (F 0+(j:ℝ)*δ) from H T le_rfl
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have h := step j (by omega)
    have h1 := ih (by omega)
    have hp : 1 ≤ c^(j+1) := one_le_pow₀ hc
    calc
      _ ≤ c*F j+δ := h
      _ ≤ c*(c^j*(F 0+(j:ℝ)*δ))+δ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hc0) le_rfl
      _ ≤ c*(c^j*(F 0+(j:ℝ)*δ)) + c^(j+1)*δ := by
        exact add_le_add le_rfl (by simpa using mul_le_mul_of_nonneg_right hp hδ)
      _ = _ := by push_cast; rw [pow_succ]; ring

theorem hybrid_exp_factor {x : ℝ} (hx : 0 ≤ x) (T : ℕ) :
    (1+x)^T ≤ exp ((T:ℝ)*x) := by
  rw [exp_natCast_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp x]) _

def binWeight (a : ℝ) (n j : ℕ) : ℝ :=
  (n.choose j:ℝ)*a^j*(1-a)^(n-j)

theorem reweight_fair {b : ℝ} (hb : 0 < b) {n j : ℕ} (hj : j ≤ n) :
    binWeight (1/2) n j * b^(n-j) =
      ((1+b)/2)^n * binWeight (1/(1+b)) n j := by
  let r := (1+b)/2
  let a := 1/(1+b)
  have h1 : r*a = 1/2 := by
    unfold r a
    field_simp
  have h2 : r*(1-a) = b/2 := by
    unfold r a
    field_simp
    ring
  unfold binWeight
  change (n.choose j:ℝ)*(1/2)^j*(1-1/2)^(n-j)*b^(n-j) =
    r^n*((n.choose j:ℝ)*a^j*(1-a)^(n-j))
  rw [show (1:ℝ)-1/2=1/2 by norm_num]
  calc
    _ = (n.choose j:ℝ)*(r*a)^j*(r*(1-a))^(n-j) := by
      rw [h1,h2,show b/2=(1/2:ℝ)*b by ring,mul_pow]
      ring
    _ = _ := by
      have hp : r^n = r^j*r^(n-j) := by
        rw [← pow_add]
        congr 1
        omega
      rw [mul_pow,mul_pow,hp]
      ring

theorem reweight_cap {b : ℝ} (hb : 0 < b) (n cap : ℕ) :
    (∑ j ∈ (range (n+1)).filter (fun j => 2*j ≤ cap), binWeight (1/2) n j * b^(n-j)) =
      ((1+b)/2)^n *
        ∑ j ∈ (range (n+1)).filter (fun j => 2*j ≤ cap), binWeight (1/(1+b)) n j := by
  rw [mul_sum]
  refine sum_congr rfl fun j hj => reweight_fair hb ?_
  exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)

#print axioms hybrid_accumulate
#print axioms reweight_cap
end Response.Regular.DotOuter
