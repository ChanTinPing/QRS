module

public import Response.Regular.ResidualBlanks
public import Response.Regular.SelfSquares
@[expose] public section

open Finset Response.ER.Warning Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C] {n : ℕ}

def join (x : StarTape V C (n+1)) (i j : V × Fin (n+1)) :=
  ∃ c, c ∈ Twin.menu (x i.1) ∧ c ∈ Twin.menu (x j.1)

def size (x : StarTape V C (n+1)) (i : V × Fin (n+1)) := ((Twin.menu (x i.1)).card:ℝ)

def cost (c : C) (i : Fin (n+1)) (y : StarWord C (n+1)) :=
  if use i c y then ((Twin.menu y).card:ℝ) * blanks y else 0

omit [Fintype V] [DecidableEq V] in
theorem size_one {x : StarTape V C (n+1)} (ok : viable x) (i) : 1 ≤ size x i := by
  rw [size,Twin.menu_size]
  exact_mod_cast ok i.1

theorem outgoing (x : StarTape V C (n+1)) (j : V × Fin (n+1)) :
    (∑ a ∈ sockets Prod.fst (wilds x) j.1, size x a) ≤ size x j * blanks (x j.1) := by
  let s := univ.filter fun i => x j.1 i = none
  have sub : sockets Prod.fst (wilds x) j.1 ⊆ s.image (fun i => (j.1,i)) := by
    intro a ha
    simp only [sockets,mem_filter] at ha
    obtain ⟨m,e⟩ := ha
    have t : x a.1 a.2 = none := congrArg Prod.fst (mem_filter.mp m).2
    exact mem_image.mpr ⟨a.2,mem_filter.mpr ⟨mem_univ _,e ▸ t⟩,Prod.ext e.symm rfl⟩
  have le := (card_le_card sub).trans card_image_le
  have eq (a) (ha : a ∈ sockets Prod.fst (wilds x) j.1) : size x a = size x j := by
    simp only [sockets,mem_filter] at ha
    rw [size,ha.2]
    rfl
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_comm (size x j),blanks,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (by unfold size; positivity)

theorem load (x : StarTape V C (n+1)) (i j : V × Fin (n+1)) (hj : j ∈ wilds x) :
    SelfClass.Load Prod.fst (join x) (wilds x) (size x) i j ≤
      ∑ c ∈ Twin.menu (x i.1), cost c j.2 (x j.1) := by
  have nn (c) (_ : c ∈ Twin.menu (x i.1)) : 0 ≤ cost c j.2 (x j.1) := by
    have z : 0 ≤ blanks (x j.1) := sum_nonneg fun _ _ => by split <;> norm_num
    unfold cost
    positivity
  unfold SelfClass.Load
  split
  next h =>
    obtain ⟨c,m,g⟩ := h
    refine le_trans ?_ (single_le_sum nn m)
    rw [cost,ite_eq_left (show use j.2 c (x j.1) from ⟨(mem_filter.mp hj).2,g⟩)]
    exact outgoing x j
  next => exact sum_nonneg nn

end Response.Regular.Residual
