module

public import Response.Regular.RawCount
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular
variable {X J : Type} [Fintype X] [Fintype J]

theorem balanced_integer (A : J → X → ℤ) (p : X → ℝ)
    (nn : ∀ x, 0 ≤ p x) (unit : ∑ x, p x = 1)
    (bal : ∀ j, ∑ x, p x * A j x = 0)
    (z : X) (pos : 0 < p z) (blank : ∀ j, A j z = 0) :
    ∃ B : ℝ, ∀ N : ℕ, ∃ t : X → ℕ,
      (∑ x, t x) = N ∧ (∀ j, ∑ x, (t x:ℤ)*A j x = 0) ∧
      (∀ x, x ≠ z → Even (t x)) ∧ (∀ x, p x = 0 → t x = 0) ∧
      (∀ x, |(t x:ℝ)-N*p x| ≤ B) := by
  obtain ⟨b,rep⟩ := residue_repeat A p nn bal
  refine ⟨(Fintype.card X+1:ℝ)*(b+2),fun N => ?_⟩
  obtain ⟨m,mb,mN,e⟩ := rep N
  obtain ⟨le,tight⟩ := raw_total nn unit mN
  let r := rawCount p N m
  let l := N - ∑ x, r x
  let t := fun x => r x + if x = z then l else 0
  have zero (x : X) (h : x ≠ z) : t x = r x := by simp [t,h]
  refine ⟨t,?_,?_,?_,?_,?_⟩
  · simp only [t,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
    exact Nat.add_sub_of_le le
  · intro j
    refine (sum_congr rfl ?_).trans (raw_balance nn mN e j)
    intro x _
    by_cases hz : x = z
    · simp [hz,blank]
    · rw [zero x hz]
  · intro x ne
    rw [zero x ne]
    exact even_two_mul _
  · intro x hx
    rw [zero x (by intro eq; exact pos.ne' (eq ▸ hx))]
    simp [r,rawCount,halfRound,hx]
  · intro x
    have rb := raw_bounds nn unit mN x
    have bd : (m:ℝ) ≤ b := by exact_mod_cast mb
    have lb : (l:ℝ) ≤ Fintype.card X*((m:ℝ)+2) := by
      unfold l r
      rwa [Nat.cast_sub le,Nat.cast_sum]
    have low : (r x:ℝ) ≤ t x := Nat.cast_le.mpr (Nat.le_add_right _ _)
    have high : (t x:ℝ) ≤ r x + (l:ℝ) := by
      simp only [t,Nat.cast_add]
      by_cases g : x = z <;> simp [g]
    have n := Nat.cast_nonneg (α:=ℝ) (Fintype.card X)
    have p0 := Nat.cast_nonneg (α:=ℝ) b
    change (r x:ℝ) ≤ N*p x ∧ N*p x - r x ≤ m+2 at rb
    apply abs_le.mpr
    constructor
    · linarith only [rb.2,low,bd,mul_nonneg n p0,n]
    · linarith only [rb.1,high,lb,mul_le_mul_of_nonneg_left bd n,p0]

end Response.Regular
