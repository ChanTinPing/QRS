module

public import CriticalQueryActualLateNativeReferenceLongCore
public import Mathlib.Algebra.Group.Fin.Basic
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph Predictable Poissonization Reference
open scoped Classical
noncomputable section

def referenceCycleOrder (m : ℕ) (b : Bool) (s : Fin (m+1)) : Equiv.Perm (Fin (m+1)) :=
  if b then
    { toFun := fun i=>s-i
      invFun := fun i=>s-i
      left_inv := fun i=>by simp [sub_eq_add_neg]
      right_inv := fun i=>by simp [sub_eq_add_neg] }
  else
    { toFun := fun i=>s+i
      invFun := fun i=>i-s
      left_inv := fun i=>by simp [sub_eq_add_neg,add_assoc]
      right_inv := fun i=>by simp [sub_eq_add_neg] }

theorem reference_cycle_order_apply {m : ℕ} (b : Bool) (s i : Fin (m+1)) :
    referenceCycleOrder m b s i=if b then s-i else s+i := by cases b <;> rfl

set_option maxHeartbeats 900000 in
theorem reference_cycle_order_masks {r m : ℕ} (e : Fin (m+1)↪Fin r)
    (b : Bool) (s : Fin (m+1)) :
    referenceCycleMasks ((referenceCycleOrder m b s).toEmbedding.trans e)=referenceCycleMasks e := by
  let O := referenceCycleOrder m b s
  have he (i : Fin (m+1)) :
      (O.toEmbedding.trans e) i=e (O i) := rfl
  have f (i : Fin (m+1)) :
      ({e (O i),e (O (i+1))}:Finset (Fin r))=
        if b then {e (O (i+1)),e (O (i+1)+1)} else {e (O i),e (O i+1)} := by
    dsimp only [O]
    cases b
    · simp only [reference_cycle_order_apply,Bool.false_eq_true,ite_false,add_assoc]
    · simp only [reference_cycle_order_apply,ite_true]
      have h : s-(i+1)+1=s-i := by abel
      rw [h]
      ext x
      simp [or_comm]
  unfold referenceCycleMasks
  ext M
  simp only [mem_image,mem_univ,true_and]
  change (∃ i : Fin (m+1),({e (O i),e (O (i+1))}:Finset (Fin r))=M) ↔ _
  simp only [f]
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    exact ⟨fun ⟨i,hi⟩=>⟨O i,hi⟩,fun ⟨i,hi⟩=>⟨O.symm i,by simpa only [O.apply_symm_apply] using hi⟩⟩
  · simp only [ite_true]
    refine ⟨fun ⟨i,hi⟩=>⟨O (i+1),hi⟩,?_⟩
    rintro ⟨i,hi⟩
    refine ⟨O.symm i-1,?_⟩
    simpa only [sub_add_cancel,O.apply_symm_apply] using hi

theorem reference_cycle_order_injective {r m : ℕ} (hm : 3≤m+1) (e : Fin (m+1)↪Fin r) :
    Function.Injective (fun bs : Bool×Fin (m+1)=>
      (referenceCycleOrder m bs.1 bs.2).toEmbedding.trans e) := by
  rintro ⟨b,s⟩ ⟨c,t⟩ h
  have hh (i : Fin (m+1)) : referenceCycleOrder m b s i=referenceCycleOrder m c t i :=
    e.injective (congrArg (fun g : Fin (m+1)↪Fin r=>g i) h)
  have hst : s=t := by
    have h0 := hh 0
    cases b <;> cases c <;> simpa [reference_cycle_order_apply] using h0
  subst t
  have hNe : (1:Fin (m+1)) ≠ -(1:Fin (m+1)) := by
    intro h
    have h2 : (2:Fin (m+1))=0 := by
      calc
        (2:Fin (m+1)) = 1+1 := by
          apply Fin.ext
          rw [Fin.val_add]
          change 2%(m+1)=(1%(m+1)+1%(m+1))%(m+1)
          rw [Nat.mod_eq_of_lt (show 1<m+1 by omega)]
        _ = -(1:Fin (m+1))+1 := congrArg (fun i=>i+1) h
        _ = 0 := neg_add_cancel 1
    have hh' := congrArg Fin.val h2
    change 2%(m+1)=0 at hh'
    rw [Nat.mod_eq_of_lt (by omega : 2<m+1)] at hh'
    omega
  have h1 := hh 1
  cases b <;> cases c
  · rfl
  · exfalso
    change (referenceCycleOrder m false s) 1=(referenceCycleOrder m true s) 1 at h1
    simp only [reference_cycle_order_apply,ite_true,Bool.false_eq_true,ite_false,sub_eq_add_neg] at h1
    exact hNe (add_left_cancel h1)
  · exfalso
    change (referenceCycleOrder m true s) 1=(referenceCycleOrder m false s) 1 at h1
    simp only [reference_cycle_order_apply,ite_true,Bool.false_eq_true,ite_false,sub_eq_add_neg] at h1
    exact hNe (add_left_cancel h1.symm)
  · rfl

#print axioms reference_cycle_order_injective
end
end JSP960.CriticalQuery.FixedSample
