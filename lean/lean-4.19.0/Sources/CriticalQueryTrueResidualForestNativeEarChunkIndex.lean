module

public import CriticalQueryTrueResidualForestNativeEarChunk
public import Mathlib.Data.List.FinRange
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

theorem forest_chunk_cycle_ofFn_get (R : V→V→Prop) (m : ℕ) (f : Fin (m+1)→V)
    (h : forestChunkCycle R (List.ofFn f)) :
    ∀ i,R (f i) (f (i+1)) := by
  intro i
  by_cases hi : i.val<m
  · have hj := List.isChain_iff_getElem.mp h.1 i.val (by simpa using hi)
    simp only [List.getElem_ofFn] at hj
    convert hj using 1
    congr 1
    apply Fin.ext
    have hm : i.val+1<m+1 := by omega
    rw [Fin.add_def]
    change (i.val+(1:Fin (m+1)).val)%(m+1)=i.val+1
    have h1 := Fin.val_natCast 1 (m+1)
    change (1:Fin (m+1)).val=1%(m+1) at h1
    rw [h1,Nat.mod_eq_of_lt (show 1<m+1 by omega),Nat.mod_eq_of_lt hm]
  · have hI : i=Fin.last m := by
      apply Fin.ext
      rw [Fin.val_last]
      have := i.isLt
      omega
    have hLast : (Fin.last m : Fin (m+1))+1=0 := by
      apply Fin.ext
      rw [Fin.add_def,Fin.val_last]
      change (m+(1:Fin (m+1)).val)%(m+1)=0
      have h1 := Fin.val_natCast 1 (m+1)
      change (1:Fin (m+1)).val=1%(m+1) at h1
      cases m with
      | zero => simp
      | succ m => rw [h1,Nat.mod_eq_of_lt (by omega : 1<m+1+1),Nat.mod_self]
    rw [hI,hLast]
    apply h.2 (f (Fin.last m)) ?_ (f 0) ?_
    · rw [List.getLast?_eq_some_getLast (by simp : List.ofFn f≠[]),List.getLast_ofFn_succ]
      simp
    · rw [List.head?_eq_some_head (by simp : List.ofFn f≠[]),List.head_ofFn]
      simp

#print axioms forest_chunk_cycle_ofFn_get
end
end JSP960.CriticalQuery.FixedSample
