module

public import CriticalQueryActualKeptStencilSources
@[expose] public section

/-! The literal probes for different retained vertices never read the same
positive birth. Long-route anchors are an initial condition, not a read. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

theorem until_special_last_mem {I : Type*} {parent : I→Option I} {spec : I→Prop} {x y : I}
    {t : List I} (h : UntilSpecial parent spec x t y) : y∈t := by
  induction h with
  | stop x hx => simp
  | more x xp t z hx hp ht ih => exact List.mem_cons_of_mem _ ih

theorem until_special_getLast?_eq {I : Type*} {parent : I→Option I} {spec : I→Prop} {x y : I}
    {t : List I} (h : UntilSpecial parent spec x t y) : t.getLast?=some y := by
  induction h with
  | stop x hx => simp
  | more x xp t z hx hp ht ih =>
    have he : t≠[] := List.ne_nil_of_mem (until_special_head_member _ _ ht)
    cases t with
    | nil => exact (he rfl).elim
    | cons a l => simpa only [List.getLast?_cons_cons] using ih

namespace ActualHullSegment

variable {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A} {S : Finset (Fin A.known)}
variable {x y : ↥(actualOrdinalHull A S)}

theorem tail_eq (s u : ActualHullSegment (hA:=hA) x) : s.tail=u.tail := by
  have h := Option.some.inj (s.parent.symm.trans u.parent)
  exact (until_special_unique _ _ s.firstParent s.anchor u.anchor s.tail u.tail
    s.path (h ▸ u.path)).2

theorem length_eq (s u : ActualHullSegment (hA:=hA) x) :
    s.ordinalList.length=u.ordinalList.length := by
  simp [ActualHullSegment.ordinalList,s.tail_eq u]

theorem anchor_value_getLast (s : ActualHullSegment (hA:=hA) x) :
    s.ordinalList.getLast?=some s.anchor.val.val := by
  have ht := until_special_getLast?_eq s.path
  unfold ActualHullSegment.ordinalList
  rw [List.getLast?_map]
  have hne : s.tail≠[]:=List.ne_nil_of_mem (until_special_head_member _ _ s.path)
  have hb : (x::s.tail).getLast?=some s.anchor := by
    cases h : s.tail with
    | nil => exact (hne h).elim
    | cons a l => rw [List.getLast?_cons_cons,←h,ht]
  rw [hb]
  rfl

theorem disjoint (s : ActualHullSegment (hA:=hA) x) (u : ActualHullSegment (hA:=hA) y)
    (hne : x≠y) (v : ↥(actualOrdinalHull A S))
    (hs : v∈x::s.tail) (hu : v∈y::u.tail) (hsv : v≠s.anchor) (huv : v≠u.anchor) : False := by
  classical
  let pa := actualOrdinalHullParent A hA S
  let sp := fun w=>w∈actualOrdinalHullSpecial A hA S
  let ch : ↥(actualOrdinalHull A S)→Option ↥(actualOrdinalHull A S) := fun w =>
    if hw : sp w then none else some (Classical.choose
      (actual_ordinal_hull_non_special_unique_child A hA S w hw))
  have hc : ∀ a b,¬sp a→pa b=some a→ch a=some b := by
    intro a b hA' h
    rw [show ch a=some (Classical.choose
      (actual_ordinal_hull_non_special_unique_child A hA S a hA')) from dite_eq_right hA']
    exact congrArg some ((Classical.choose_spec
      (actual_ordinal_hull_non_special_unique_child A hA S a hA')).2 b h).symm
  exact reduced_ancestry_tip_first_sites_disjoint pa ch sp hc
    x y s.firstParent u.firstParent s.anchor u.anchor s.tail u.tail
    s.path u.path s.parent u.parent s.tipSpecial u.tipSpecial hne v hs hu hsv huv

theorem mixed_read_routed (s : ActualHullSegment (hA:=hA) x) (m : ℕ)
    (hm : m+1≤s.ordinalList.length) (j : Fin m) :
    let ch := ordinal_mixed_suffix_of_tip_first A hA m s.ordinalList hm
      (actual_hull_segment_is_parent_chain s)
    ∃ v∈x::s.tail,v≠s.anchor ∧ v.val.val=ch.vertex j.succ := by
  let full := s.ordinalList
  let cut := full.take (m+1)
  have hm' : m+1≤full.length := hm
  have hj := j.isLt
  have hl : cut.length=m+1 := by simp [cut,List.length_take,Nat.min_eq_left hm']
  have hi : (j.val+1)<cut.reverse.length := by simp only [List.length_reverse,hl]; omega
  let q := m-(j.val+1)
  have hq : q<full.length := by dsimp [q]; omega
  have hlt : q<full.length-1 := by dsimp [q]; omega
  have hval : (ordinal_mixed_suffix_of_tip_first A hA m full hm
      (actual_hull_segment_is_parent_chain s)).vertex j.succ=full[q]'hq := by
    change cut.reverse[j.val+1]'hi=full[q]'hq
    rw [List.getElem_reverse]
    have he : cut.length-1-(j.val+1)=q := by simp [q,hl]
    simp only [he]
    unfold cut
    rw [List.getElem_take]
  have hv : full[q]'hq∈full := List.getElem_mem hq
  change full[q]'hq∈(x::s.tail).map (fun w=>w.val.val) at hv
  obtain ⟨v,hv,he⟩:=List.mem_map.mp hv
  refine ⟨v,hv,?_,he.trans hval.symm⟩
  have hc : full.Pairwise (· > ·) :=
    List.isChain_iff_pairwise.mp ((actual_hull_segment_is_parent_chain s).imp
      (fun a b h=>hA.2 a b h))
  have hstrict := List.pairwise_iff_getElem.mp hc q (full.length-1) hq (by omega) hlt
  have hlast : full[full.length-1]=s.anchor.val.val := by
    have h := s.anchor_value_getLast
    change full.getLast?=some _ at h
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  intro hv'
  subst v
  rw [hlast,←he] at hstrict
  exact (lt_irrefl _ hstrict)

end ActualHullSegment

#print axioms ActualHullSegment.disjoint
#print axioms ActualHullSegment.mixed_read_routed
end
end JSP960.CriticalQuery.FixedSample
