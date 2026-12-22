module

public import CriticalQueryTrueResidualForestCyclicLoopBudget
public import Mathlib.Algebra.Group.Fin.Basic
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

def forestCyclicTapeWeight {n : ℕ} [NeZero n] (P : V→V→ℝ) (g : Fin n→V) : ℝ :=
  ∏ i : Fin n,P (g i) (g (i+1))

theorem forest_cyclic_tape_rotation
    {n : ℕ} [NeZero n] (P : V→V→ℝ) (g : Fin n→V) (s : Fin n) :
    forestCyclicTapeWeight P (fun i=>g (i+s))=forestCyclicTapeWeight P g := by
  unfold forestCyclicTapeWeight
  refine Fintype.prod_equiv (Equiv.addRight s) _ _ ?_
  intro i
  change P (g (i+s)) (g ((i+1)+s))=P (g (i+s)) (g ((i+s)+1))
  congr 2
  abel

def forestCyclicTapeCollision {n : ℕ} [NeZero n] [Fintype V] [DecidableEq V]
    (P : V→V→ℝ) (i j : Fin n) : ℝ :=
    ∑ g : (Fin n→V),if g i=g j then forestCyclicTapeWeight P g else 0

theorem forest_cyclic_tape_collision_rotation
    {n : ℕ} [NeZero n] [Fintype V] [DecidableEq V]
    (P : V→V→ℝ) (i j : Fin n) :
    forestCyclicTapeCollision P i j=forestCyclicTapeCollision P 0 (j-i) := by
  unfold forestCyclicTapeCollision
  refine (Fintype.sum_equiv (Equiv.piCongrLeft (fun _ : Fin n=>V) (Equiv.addRight (-i))) _ _ ?_)
  intro g
  have hR (c : Fin n) :
      (Equiv.piCongrLeft (fun _ : Fin n=>V) (Equiv.addRight (-i)) g) c = g (c+i) := by
    simp [Equiv.piCongrLeft,Equiv.addRight]
  have he : (j-i)+i=j := sub_add_cancel _ _
  have hfun : (Equiv.piCongrLeft (fun _ : Fin n=>V) (Equiv.addRight (-i)) g)=fun c=>g (c+i) :=
    funext hR
  rw [hfun]
  dsimp only
  simp only [zero_add, he, forest_cyclic_tape_rotation]

theorem forest_cyclic_tape_collision_symm
    {n : ℕ} [NeZero n] [Fintype V] [DecidableEq V]
    (P : V→V→ℝ) (i j : Fin n) :
    forestCyclicTapeCollision P i j=forestCyclicTapeCollision P j i := by
  unfold forestCyclicTapeCollision
  apply sum_congr rfl
  intro g _
  by_cases h : g i=g j
  · rw [ite_eq_left h,ite_eq_left h.symm]
  · rw [ite_eq_right h,ite_eq_right (fun h'=>h h'.symm)]

theorem forest_cyclic_tape_collision_noninj_bound
    {n : ℕ} [NeZero n] [Fintype V] [DecidableEq V]
    (P : V→V→ℝ) (hP : ∀ x y,0≤P x y) (R : ℝ) (hR : 0≤R)
    (h : ∀ i j : Fin n,i≠j → forestCyclicTapeCollision P i j≤R) :
    (∑ g : (Fin n→V),if Function.Injective g then 0 else forestCyclicTapeWeight P g)≤
      (n:ℝ)^2*R := by
  classical
  let F := fun (g : Fin n→V) (i j : Fin n)=>
    if i≠j ∧ g i=g j then forestCyclicTapeWeight P g else 0
  have hn (g : Fin n→V) : 0≤forestCyclicTapeWeight P g :=
    prod_nonneg (fun i _=>hP _ _)
  have hFn (g : Fin n→V) (i j : Fin n) : 0≤F g i j := by
    unfold F; split
    · exact hn g
    · exact le_rfl
  calc
    _ ≤ ∑ g : (Fin n→V),∑ i,∑ j,F g i j := by
      apply sum_le_sum
      intro g _
      by_cases hg : Function.Injective g
      · rw [ite_eq_left hg]
        exact sum_nonneg (fun i _=>sum_nonneg (fun j _=>hFn g i j))
      · rw [ite_eq_right hg]
        have hw : ∃ i j : Fin n,i≠j ∧ g i=g j := by
          unfold Function.Injective at hg
          push Not at hg
          obtain ⟨i,j,heq,hne⟩ := hg
          exact ⟨i,j,hne,heq⟩
        obtain ⟨i,j,hij⟩ := hw
        calc
          _ = F g i j := by unfold F; rw [ite_eq_left hij]
          _ ≤ ∑ j,F g i j := single_le_sum (fun j _=>hFn g i j) (mem_univ j)
          _ ≤ _ := single_le_sum (fun i _=>sum_nonneg (fun j _=>hFn g i j)) (mem_univ i)
    _ = ∑ i : Fin n,∑ j : Fin n,∑ g : (Fin n→V),F g i j := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ ≤ ∑ _i : Fin n,∑ _j : Fin n,R := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      by_cases hij : i=j
      · simp only [F,hij,ne_eq,not_true_eq_false,false_and,ite_false,sum_const_zero,hR]
      · have he : (∑ g : (Fin n→V),F g i j)=forestCyclicTapeCollision P i j := by
          unfold forestCyclicTapeCollision
          apply sum_congr rfl
          intro g _
          unfold F
          by_cases heq : g i=g j
          · rw [ite_eq_left ⟨hij,heq⟩,ite_eq_left heq]
          · rw [ite_eq_right (fun ht=>heq ht.2),ite_eq_right heq]
        exact he.trans_le (h i j hij)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end
end JSP960.CriticalQuery.FixedSample

