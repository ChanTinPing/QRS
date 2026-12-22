module

public import CriticalQueryTrueResidualForestNativeEarChart
public import CriticalQueryTrueResidualForestNativeEarBlocks
public import Mathlib.Data.List.FinRange
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

theorem forest_cyclic_transition_exists (n : ℕ) [NeZero n]
    (P : Fin n→Prop) (hin : ∃ i,P i) (hout : ∃ i,¬P i) :
    ∃ i,P i∧¬P (i+1) := by
  classical
  by_contra! h
  let S : Finset (Fin n) := univ.filter P
  have hs : S.Nonempty := by
    obtain ⟨x,hx⟩ := hin
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have H := forest_fin_cycle_nonempty_closed n S hs
    (fun x hx=>mem_filter.mpr ⟨mem_univ _,h x (mem_filter.mp hx).2⟩)
  obtain ⟨y,hy⟩ := hout
  have H' : y∈S := by rw [H]; exact mem_univ _
  exact hy (mem_filter.mp H').2

theorem forest_cycle_linearize_outside (G : SimpleGraph V) (P : V→Prop)
    (m : ℕ) (hm : 2≤m+1) (g : Fin (m+1)→V) (hg : Function.Injective g)
    (hAdj : ∀ i,G.Adj (g i) (g (i+1)))
    (hIn : ∃ i,P (g i)) (hOut : ∃ i,¬P (g i)) :
    ∃ a l, ¬P a ∧ P ((a::l).getLast (by simp)) ∧
      (a::l).Nodup ∧ List.IsChain G.Adj (a::l) ∧
      G.Adj ((a::l).getLast (by simp)) a ∧
      (∀ x,x∈a::l ↔ ∃ i,g i=x) := by
  obtain ⟨i,hi,hout⟩ := forest_cyclic_transition_exists (m+1) (fun z=>P (g z)) hIn hOut
  let r := i+1
  let f : Fin (m+1)→V := fun j=>g (j+r)
  have hf : Function.Injective f := fun x y h=>add_right_cancel (hg h)
  have hh : ∀ j,G.Adj (f j) (f (j+1)) := by
    intro j
    simpa only [f,show j+1+r=j+r+1 by abel] using hAdj (j+r)
  have h0 : f 0=g (i+1) := by simp [f,r]
  have hLast : f (Fin.last m)=g i := by
    unfold f r
    congr 1
    have hL : (Fin.last m : Fin (m+1))+1=0 := by
      apply Fin.ext
      rw [Fin.add_def,Fin.val_last]
      change (m+(1:Fin (m+1)).val)%(m+1)=0
      have h1 := Fin.val_natCast 1 (m+1)
      change (1:Fin (m+1)).val=1%(m+1) at h1
      rw [h1,Nat.mod_eq_of_lt (show 1<m+1 by omega),Nat.mod_self]
    rw [←add_assoc,add_comm (Fin.last m) i,add_assoc,hL,add_zero]
  let a := f 0
  let l := List.ofFn (fun j : Fin m=>f j.succ)
  have he : a::l=List.ofFn f := (List.ofFn_succ (f:=f)).symm
  have ht : (a::l).getLast (by simp)=g i := by
    simpa only [he,List.getLast_ofFn_succ] using hLast
  refine ⟨a,l,?_,?_,?_,?_,?_,?_⟩
  · simpa [a,h0] using hout
  · simpa only [ht] using hi
  · rw [he,List.nodup_ofFn]; exact hf
  · rw [he,List.isChain_iff_getElem]
    intro j hj
    simp only [List.getElem_ofFn]
    have hj' : j<m := by simpa using hj
    convert hh (⟨j, by omega⟩ : Fin (m+1)) using 1
    congr 1
    apply Fin.ext
    have hJ : j+1<m+1 := by simpa using hj
    rw [Fin.add_def]
    change j+1=(j+(1:Fin (m+1)).val)%(m+1)
    have h1 := Fin.val_natCast 1 (m+1)
    change (1:Fin (m+1)).val=1%(m+1) at h1
    rw [h1,Nat.mod_eq_of_lt (show 1<m+1 by omega),Nat.mod_eq_of_lt hJ]
  · rw [ht,show a=g (i+1) from h0]
    exact hAdj i
  · intro x
    rw [he,List.mem_ofFn]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j+r,hj⟩
    · rintro ⟨j,hj⟩
      exact ⟨j-r,by simp only [f,sub_add_cancel]; exact hj⟩

#print axioms forest_cycle_linearize_outside
end
end JSP960.CriticalQuery.FixedSample
