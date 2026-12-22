module

public import CriticalQueryTrueResidualForestNativeEarContained
public import CriticalQueryTrueResidualForestNativeEarChunkIndex
public import Mathlib.Data.List.FinRange
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical Fin.NatCast
noncomputable section

theorem forest_cycle_order_is_rotation_or_reflection (m : ℕ)
    (f : Fin (m+2)→Fin (m+2)) (hf : Function.Injective f)
    (hA : ∀ i,f (i+1)=f i+1 ∨ f (i+1)=f i-1) :
    ∃ d : Bool,∀ i,f i=f 0+(if d then i else -i) := by
  let R (x y : Fin (m+2)) := y=x+1 ∨ y=x-1
  have hc : List.IsChain R (List.ofFn f) := by
    rw [List.isChain_iff_getElem]
    intro j hj
    simp only [List.getElem_ofFn]
    have hj' : j<m+1 := by simpa using hj
    have h := hA (⟨j,by omega⟩ : Fin (m+2))
    change R (f _) (f _) at h
    convert h using 1
    congr 1
    apply Fin.ext
    rw [Fin.add_def]
    change j+1=(j+(1:Fin (m+2)).val)%(m+2)
    have h1 := Fin.val_natCast 1 (m+2)
    change (1:Fin (m+2)).val=1%(m+2) at h1
    rw [h1,Nat.mod_eq_of_lt (by omega : 1<m+2),Nat.mod_eq_of_lt (by omega : j+1<m+2)]
  let L := List.ofFn (fun i : Fin m=>f i.succ.succ)
  have he : List.ofFn f=f 0::f 1::L := by rw [List.ofFn_succ,List.ofFn_succ]; rfl
  rw [he] at hc
  have hn : (f 0::f 1::L).Nodup := he ▸ List.nodup_ofFn_ofInjective hf
  rcases hA 0 with hF|hB
  · have ha : f 1=Equiv.addRight 1 (f 0) := by simpa using hF
    have hC := forest_polygon_directed_chain (Equiv.addRight (1:Fin (m+2))) (f 0) (f 1) L ha hn
      (by simpa only [Equiv.addRight_symm_apply,sub_eq_add_neg,R] using! hc)
    refine ⟨true,?_⟩
    intro i
    refine Fin.cases ?_ (fun j=>?_ ) i
    · simp
    · have ht : (f 1::L)=(List.ofFn (fun j : Fin (m+1)=>f j.succ)) := (List.ofFn_succ (f:=fun j : Fin (m+1)=>f j.succ)).symm
      have hGet := forest_polygon_chain_get (Equiv.addRight (1:Fin (m+2))) (f 0)
        (f 1::L) hC j.val (by rw [ht,List.length_ofFn]; exact j.isLt)
      rw [List.getElem_of_eq ht,List.getElem_ofFn,forest_fin_cycle_forward_iterate] at hGet
      have hs : ((j.val+1:ℕ):Fin (m+2))=j.succ := by
        apply Fin.ext
        rw [Fin.val_natCast,Fin.val_succ,Nat.mod_eq_of_lt (by have := j.isLt; omega)]
      rw [hs] at hGet
      simpa only [ite_true] using hGet
  · have ha : f 1=(Equiv.addRight (1:Fin (m+2))).symm (f 0) := by
      simpa [Equiv.addRight_symm_apply,sub_eq_add_neg] using hB
    have hC := forest_polygon_directed_chain_reverse (Equiv.addRight (1:Fin (m+2))) (f 0) (f 1) L ha hn
      (by simpa only [Equiv.addRight_symm_apply,sub_eq_add_neg,R] using! hc)
    refine ⟨false,?_⟩
    intro i
    refine Fin.cases ?_ (fun j=>?_ ) i
    · simp
    · have ht : (f 1::L)=(List.ofFn (fun j : Fin (m+1)=>f j.succ)) := (List.ofFn_succ (f:=fun j : Fin (m+1)=>f j.succ)).symm
      have hGet := forest_polygon_chain_get (Equiv.addRight (1:Fin (m+2))).symm (f 0)
        (f 1::L) hC j.val (by rw [ht,List.length_ofFn]; exact j.isLt)
      rw [List.getElem_of_eq ht,List.getElem_ofFn,forest_fin_cycle_backward_iterate] at hGet
      have hs : ((j.val+1:ℕ):Fin (m+2))=j.succ := by
        apply Fin.ext
        rw [Fin.val_natCast,Fin.val_succ,Nat.mod_eq_of_lt (by have := j.isLt; omega)]
      rw [hs] at hGet
      simpa only [Bool.false_eq_true,ite_false,sub_eq_add_neg] using hGet

#print axioms forest_cycle_order_is_rotation_or_reflection
end
end JSP960.CriticalQuery.FixedSample
