module

-- Source-only: split a physical chronological word at a nominated arrival.
public import TrueFourCycleAdjacentOpenPositiveBlock
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section
variable {I : Type*} [Fintype I]

omit [Fintype I] in
private theorem adjacent_predecessor_append_left {p q : ℕ}
    (z : I) (x : Fin p→I) (y : Fin q→I) (i : Fin p) :
    (Fin.cons (α:=fun _ : Fin (p+q+1)=>I) z (Fin.append x y))
      (Fin.castAdd q i).castSucc = (Fin.cons (α:=fun _ : Fin (p+1)=>I) z x) i.castSucc := by
  cases p with
  | zero => exact Fin.elim0 i
  | succ p =>
    refine Fin.cases ?_ (fun j=>?_) i
    · have h : (Fin.castAdd q (0:Fin (p+1))).castSucc=0 := Fin.ext rfl
      simp only [h,Fin.castSucc_zero,Fin.cons_zero]
    · have h : (Fin.castAdd q j.succ).castSucc =
          (Fin.castAdd q j.castSucc).succ := Fin.ext rfl
      simp only [h,←Fin.succ_castSucc,Fin.cons_succ,Fin.append_left]

omit [Fintype I] in
theorem adjacent_predecessor_append_right {p q : ℕ}
    (z : I) (x : Fin p→I) (y : Fin q→I) (i : Fin q) :
    (Fin.cons (α:=fun _ : Fin (p+q+1)=>I) z (Fin.append x y))
      (Fin.natAdd p i).castSucc =
        (Fin.cons (α:=fun _ : Fin (q+1)=>I) (effectiveWalkTarget z x) y) i.castSucc := by
  cases q with
  | zero => exact Fin.elim0 i
  | succ q =>
    refine Fin.cases ?_ (fun j=>?_) i
    · cases p with
      | zero =>
        have h : (Fin.natAdd 0 (0:Fin (q+1))).castSucc=0 := Fin.ext rfl
        simp only [h,Fin.castSucc_zero,Fin.cons_zero,effectiveWalkTarget]
      | succ p =>
        have h : (Fin.natAdd (p+1) (0:Fin (q+1))).castSucc =
            (Fin.castAdd (q+1) (Fin.last p)).succ := Fin.ext (by
              simp only [Fin.val_natAdd,Fin.val_castAdd,Fin.val_castSucc,Fin.val_succ,
                Fin.val_last,Fin.val_zero,Nat.add_zero])
        rw [h]
        simp only [Fin.cons_succ,Fin.append_left,Fin.castSucc_zero,Fin.cons_zero,effectiveWalkTarget]
    · have h : (Fin.natAdd p j.succ).castSucc =
          (Fin.natAdd p j.castSucc).succ := Fin.ext (by
            simp only [Fin.val_natAdd,Fin.val_castSucc,Fin.val_succ]
            omega)
      simp only [h,←Fin.succ_castSucc,Fin.cons_succ,Fin.append_right]

omit [Fintype I] in
theorem adjacent_positive_appended_target {p q : ℕ}
    (z : I) (x : Fin p→I) (y : Fin q→I) :
    effectiveWalkTarget z (Fin.append x y) = effectiveWalkTarget (effectiveWalkTarget z x) y := by
  cases q with
  | zero =>
    cases p with
    | zero => rfl
    | succ p =>
      change Fin.append x y (Fin.last p) = x (Fin.last p)
      have h : (Fin.last p : Fin (p+1+0))=Fin.castAdd 0 (Fin.last p) := Fin.ext rfl
      exact (congrArg (Fin.append x y) h).trans (Fin.append_left x y _)
  | succ q =>
    change Fin.append x y (Fin.last (p+q))=y (Fin.last q)
    have h : Fin.last (p+q)=Fin.natAdd p (Fin.last q) := Fin.ext rfl
    exact (congrArg (Fin.append x y) h).trans (Fin.append_right x y _)

/-- No time order is changed: the row of the second block starts from
the actual final label of the first block, also when that block is empty. -/
theorem adjacent_positive_appended_weight {p q : ℕ}
    (A : Fin p→AdjacentOpenPositiveStep I) (B : Fin q→AdjacentOpenPositiveStep I)
    (z : I) (x : Fin p→I) (y : Fin q→I) :
    adjacentPositiveBlockWeight (Fin.append A B) z (Fin.append x y) =
      adjacentPositiveBlockWeight A z x *
      adjacentPositiveBlockWeight B (effectiveWalkTarget z x) y := by
  unfold adjacentPositiveBlockWeight
  rw [Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [Fin.append_left,adjacent_predecessor_append_left,Fin.append_left]
  · apply Finset.prod_congr rfl
    intro i _
    rw [Fin.append_right,adjacent_predecessor_append_right,Fin.append_right]

/-- Prefix, gap, nominated arrival and suffix on the same physical
word. The recorded labels are available for the repeat/chord predicate;
there is no averaging over a substituted predecessor. -/
theorem adjacent_positive_marked_block_weight {p q r : ℕ}
    (A : Fin p→AdjacentOpenPositiveStep I) (B : Fin q→AdjacentOpenPositiveStep I)
    (M : AdjacentOpenPositiveStep I) (C : Fin r→AdjacentOpenPositiveStep I)
    (z : I) (x : Fin p→I) (y : Fin q→I) (u : I) (w : Fin r→I) :
    adjacentPositiveBlockWeight (Fin.append A (Fin.append B (Fin.cons M C)))
        z (Fin.append x (Fin.append y (Fin.cons u w))) =
      adjacentPositiveBlockWeight A z x *
      (adjacentPositiveBlockWeight B (effectiveWalkTarget z x) y *
      (M.weight (effectiveWalkTarget (effectiveWalkTarget z x) y) u *
        adjacentPositiveBlockWeight C u w)) := by
  rw [adjacent_positive_appended_weight,adjacent_positive_appended_weight]
  let z' := effectiveWalkTarget (effectiveWalkTarget z x) y
  have h : adjacentPositiveBlockWeight (Fin.cons M C) z' (Fin.cons u w) =
      M.weight z' u * adjacentPositiveBlockWeight C u w := by
    unfold adjacentPositiveBlockWeight
    rw [Fin.prod_univ_succ]
    simp only [←Fin.succ_castSucc,Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ]
  rw [show effectiveWalkTarget (effectiveWalkTarget z x) y = z' from rfl,h]

#print axioms adjacent_positive_marked_block_weight
end
end JSP960.TrueFourCycle
