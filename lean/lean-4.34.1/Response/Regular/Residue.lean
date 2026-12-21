module

public import Response.Regular.Decay
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular
variable {X J : Type} [Fintype X]

theorem finite_return {D : Type} [Fintype D] (f : ℕ → D) :
    ∃ B : ℕ, ∀ n : ℕ, ∃ m ≤ B, m ≤ n ∧ f m = f n := by
  let t (i : D) : ℕ := if h : ∃ n, f n = i then Nat.find h else 0
  refine ⟨univ.sup t,fun n => ⟨t (f n),le_sup (mem_univ _),?_⟩⟩
  have e : ∃ m, f m = f n := ⟨n,rfl⟩
  unfold t
  rw [dite_eq_left e]
  exact ⟨Nat.find_min' e rfl,Nat.find_spec e⟩

def halfRound (p : X → ℝ) (N : ℕ) (x : X) := ⌊N*p x/2⌋₊

def residue (A : J → X → ℤ) (p : X → ℝ) (N : ℕ) (j : J) :=
  ∑ x, (halfRound p N x:ℤ)*A j x

theorem residue_bound (A : J → X → ℤ) (p : X → ℝ) (nn : ∀ x, 0 ≤ p x)
    (bal : ∀ j, ∑ x, p x * A j x = 0) (N : ℕ) (j : J) :
    |residue A p N j| ≤ ∑ x, |A j x| := by
  suffices |(residue A p N j:ℝ)| ≤ ∑ x, |(A j x:ℝ)| by exact_mod_cast this
  have e : (residue A p N j:ℝ) = ∑ x, ((halfRound p N x:ℝ)-N*p x/2)*A j x := by
    unfold residue
    push_cast
    simp_rw [sub_mul,show ∀ x, (N:ℝ)*p x/2*A j x = (N:ℝ)/2*(p x*A j x) by intro x;ring]
    rw [sum_sub_distrib,← mul_sum,bal,mul_zero,sub_zero]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ?_)
  unfold halfRound
  have n := nn x
  exact ⟨by linarith only [Nat.lt_floor_add_one (N*p x/2)],
    by linarith only [Nat.floor_le (show 0 ≤ N*p x/2 by positivity)]⟩

theorem residue_repeat [Fintype J] (A : J → X → ℤ) (p : X → ℝ) (nn : ∀ x, 0 ≤ p x)
    (bal : ∀ j, ∑ x, p x * A j x = 0) :
    ∃ B : ℕ, ∀ n : ℕ, ∃ m ≤ B, m ≤ n ∧ residue A p m = residue A p n := by
  let b := fun j => ∑ x, |A j x|
  let f : ℕ → ((j : J) → ↥(Icc (-(b j)) (b j))) :=
    fun n j => ⟨residue A p n j,mem_Icc.mpr (abs_le.mp (residue_bound A p nn bal n j))⟩
  obtain ⟨B,h⟩ := finite_return f
  refine ⟨B,fun n => ?_⟩
  obtain ⟨m,l,e,s⟩ := h n
  exact ⟨m,l,e,funext fun j => congrArg Subtype.val (congrFun s j)⟩

end Response.Regular
