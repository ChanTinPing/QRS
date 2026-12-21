module

public import Response.Regular.DisjointRecord
public import Response.Regular.InputMenu
public import Mathlib.Data.Fintype.Prod
@[expose] public section

open Finset Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular
variable {S V C U : Type} {d : ℕ} [DecidableEq U]

def proposalEnd (F : Finset (Proposal U d)) (z : ↥F × Bool) := endpointSlot z.1.val z.2

def slotList (F : Finset (Proposal U d)) (v : U) :=
  univ.filter fun i => ∃ z, proposalEnd F z = (v,i)

theorem slot_count [Fintype U] {F : Finset (Proposal U d)}
    (inj : Function.Injective (proposalEnd F)) :
    (∑ v, (slotList F v).card) = 2 * F.card := by
  let l := fun z => (proposalEnd F z).1
  have e (v : U) : (slotList F v).card = (univ.filter fun z => l z = v).card := by
    symm
    refine card_bij (fun z _ => (proposalEnd F z).2) ?_ ?_ ?_
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _,z,Prod.ext (mem_filter.mp hz).2 rfl⟩
    · intro z hz y hy eq
      exact inj (Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hy).2.symm) eq)
    · intro i hi
      obtain ⟨z,hz⟩ := (mem_filter.mp hi).2
      exact ⟨z,mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst hz⟩,congrArg Prod.snd hz⟩
  simp_rw [e]
  simpa [mul_comm] using sum_fiberwise univ l (fun _ => (1:ℕ))

def recordColour (a : U → C) (F : Finset (Proposal U d)) (v : U) (i : Fin d) :=
  if q : ∃ z, proposalEnd F z = (v,i)
  then a (endpointSlot q.choose.1.val (!q.choose.2)).1 else a v

namespace SupportData
variable [Fintype C] [LinearOrder C] [Fintype U]
    {G : Net S V} {m : S → Option C} {h : V → Option C}
    {u : U → V} {f : U × Fin d → S} {a b : U → C} (D : SupportData G m h u f a b)
include D

theorem menu {F : Finset (Proposal U d)} (E : recorded G m f a b = F) (v : U) (i : Fin d) :
    m (G.rev (f (v,i))) ∈ inputMenu (a v) (b v) (slotList F v) (recordColour a F v) i := by
  subst F
  unfold inputMenu
  split
  next t =>
    have g := (mem_filter.mp t).2
    have p := record_pair g.choose.1.property g.choose.2
    change G.rev (f (proposalEnd _ g.choose)) = _ at p
    rw [g.choose_spec] at p
    rw [p,recordColour,dif_pos g]
    cases e : m _ with
    | none => exact mem_insert_self _ _
    | some c =>
      have ce := D.valid.sent e
      rw [D.src,D.centres] at ce
      rw [← ce]
      exact mem_insert_of_mem (mem_singleton_self _)
  next t =>
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro e
    rcases mem_insert.mp e with l|r
    · exact ((D.valid.centre _ _).mp (D.centres v) _).mpr rfl _
        ((G.dst_rev _).trans (D.src (v,i))) l
    · have hp : selectSlot G m f b (v,i) := mem_singleton.mp r
      obtain ⟨x,hx,w|⟨_,w⟩⟩ := D.appears hp
      · exact t (mem_filter.mpr ⟨mem_univ _,(⟨x,hx⟩,false),w⟩)
      · exact t (mem_filter.mpr ⟨mem_univ _,(⟨x,hx⟩,true),w⟩)

end SupportData
end Response.Regular
