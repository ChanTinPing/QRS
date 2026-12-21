module

public import CriticalQueryActualLateNativeCyclicPGWFibreMass
public import Mathlib.Data.List.Nodup
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def nativePgwChildBijection (B : Finset V) (l : List V) (hl : l.Nodup) (h : l.toFinset=B) :
    Fin B.card≃↥B := by
  have he : B.card=l.length := by rw [←h,List.toFinset_card_of_nodup hl]
  let f : Fin B.card→↥B := fun i=>⟨l.get ((finCongr he) i),by
    exact (congrArg (fun S : Finset V=>l.get ((finCongr he) i)∈S) h).mp
      (List.mem_toFinset.mpr (List.get_mem l _))⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j h
    exact (finCongr he).injective ((List.nodup_iff_injective_get.mp hl) (congrArg Subtype.val h))
  · intro x
    have hx : x.val∈l := List.mem_toFinset.mp (h.symm ▸ x.property)
    obtain ⟨i,hi,hget⟩ := List.mem_iff_getElem.mp hx
    refine ⟨(finCongr he).symm ⟨i,hi⟩,?_⟩
    apply Subtype.ext
    simpa [f] using hget

def nativePgwChildOrder (B : Finset V) (l : List V) (hl : l.Nodup) (h : l.toFinset=B) :
    Equiv.Perm (Fin B.card) :=
  (nativePgwChildBijection B l hl h).trans ((Fintype.equivFin ↥B).trans (finCongr (Fintype.card_coe B)))

theorem native_pgw_child_order_injective (B : Finset V)
    (l l' : List V) (hl : l.Nodup) (hl' : l'.Nodup)
    (h : l.toFinset=B) (h' : l'.toFinset=B)
    (he : nativePgwChildOrder B l hl h=nativePgwChildOrder B l' hl' h') :
    l=l' := by
  have heB : (nativePgwChildBijection B l hl h)=(nativePgwChildBijection B l' hl' h') := by
    apply Equiv.ext
    intro i
    apply ((Fintype.equivFin ↥B).trans (finCongr (Fintype.card_coe B))).injective
    exact congrArg (fun b : Equiv.Perm (Fin B.card)=>b i) he
  have hlen : B.card=l.length := by rw [←h,List.toFinset_card_of_nodup hl]
  have hlen' : B.card=l'.length := by rw [←h',List.toFinset_card_of_nodup hl']
  apply List.ext_get (hlen.symm.trans hlen')
  intro i hi hi'
  let z : Fin B.card := ⟨i,by omega⟩
  have hv := congrArg (fun p : Fin B.card≃↥B => (p z).val) heB
  exact hv

#print axioms native_pgw_child_order_injective
end
end JSP960.CriticalQuery.FixedSample

