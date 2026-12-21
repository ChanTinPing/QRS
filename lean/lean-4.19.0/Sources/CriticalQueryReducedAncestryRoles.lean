module

public import CriticalQueryStencilShapeCounting
@[expose] public section

/-! Suppressing unmarked, non-branching vertices leaves O(k) reduced
ancestry roles. Each node has at most one parent, so the bound is a
finite child-incidence identity, not a probabilistic assertion. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def ancestryDegree (parent : I→Option I) (x : I) : ℕ :=
  ((univ : Finset I).filter (fun y=>parent y=some x)).card

def ancestryRoots (parent : I→Option I) : Finset I :=
  univ.filter (fun x=>parent x=none)

def ancestryLeaves (parent : I→Option I) : Finset I :=
  univ.filter (fun x=>ancestryDegree parent x=0)

def ancestryBranches (parent : I→Option I) : Finset I :=
  univ.filter (fun x=>2≤ancestryDegree parent x)

theorem ancestry_degree_sum (parent : I→Option I) :
    (∑ x,ancestryDegree parent x)+(ancestryRoots parent).card=Fintype.card I := by
  classical
  unfold ancestryDegree ancestryRoots
  simp only [card_eq_sum_ones,sum_filter]
  rw [sum_comm,←sum_add_distrib]
  calc
    _= ∑ y : I, (1:ℕ) := by
      apply sum_congr rfl
      intro y _
      cases hy : parent y <;> simp [hy]
    _=_ := by simp

theorem ancestry_branch_root_le_leaves (parent : I→Option I) :
    (ancestryBranches parent).card+(ancestryRoots parent).card≤(ancestryLeaves parent).card := by
  classical
  have h (x : I) : (if 2≤ancestryDegree parent x then (1:ℕ) else 0)+1≤
      ancestryDegree parent x+(if ancestryDegree parent x=0 then 1 else 0) := by
    split <;> split <;> omega
  have H := sum_le_sum (s:=(univ : Finset I)) (fun x _=>h x)
  have hB : (∑ x,if 2≤ancestryDegree parent x then (1:ℕ) else 0)=(ancestryBranches parent).card := by
    unfold ancestryBranches
    rw [card_eq_sum_ones,sum_filter]
  have hL : (∑ x,if ancestryDegree parent x=0 then (1:ℕ) else 0)=(ancestryLeaves parent).card := by
    unfold ancestryLeaves
    rw [card_eq_sum_ones,sum_filter]
  simp only [sum_add_distrib,hB,hL,sum_const,card_univ,smul_eq_mul,mul_one] at H
  have hD := ancestry_degree_sum parent
  omega

theorem reduced_ancestry_special_roles_card (parent : I→Option I) (S : Finset I)
    (hS : ancestryLeaves parent⊆S) :
    ((ancestryRoots parent∪ancestryBranches parent)∪S).card≤2*S.card := by
  have h0 := ancestry_branch_root_le_leaves parent
  have hS' := card_le_card hS
  have h₁ := card_union_le (ancestryRoots parent) (ancestryBranches parent)
  have h₂ := card_union_le (ancestryRoots parent∪ancestryBranches parent) S
  omega

#print axioms reduced_ancestry_special_roles_card
end
end JSP960.CriticalQuery.Predictable

