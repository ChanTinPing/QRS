module

public import CriticalQueryActualStencilFactorFactories
public import CriticalQueryCompressedAncestorSegments
public import Mathlib.Data.List.Chain
@[expose] public section

/-! Convert the genuine compressed ancestry lists to the ordered connectors.
The last s steps of a long reduced edge are obtained by taking s+1
points in its tip-first list, then reversing. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

theorem labelled_ancestry_from_until_special
    {I : Type*} (F : AbstractOrdinalFIFO) (par : I→Option I) (special : I→Prop)
    (lab : I→ℕ) (hPar : ∀ x y,par x=some y→F.parent (lab x)=some (lab y))
    (a b : I) (t : List I) (h : UntilSpecial par special a t b) :
    (t.map lab).head?=some (lab a) ∧
      List.IsChain (fun x y=>F.parent x=some y) (t.map lab) := by
  induction h with
  | stop x hx => simp
  | more x y t z hX hY hT ih =>
    refine ⟨rfl,?_⟩
    obtain ⟨u,he⟩:=List.head?_eq_some_iff.mp ih.1
    rw [List.map_cons,he,List.isChain_cons_cons]
    refine ⟨hPar _ _ hY,?_⟩
    exact he ▸ ih.2

theorem labelled_ancestry_segment_full
    {I : Type*} (F : AbstractOrdinalFIFO) (par : I→Option I) (special : I→Prop)
    (lab : I→ℕ) (hPar : ∀ x y,par x=some y→F.parent (lab x)=some (lab y))
    (tip a b : I) (t : List I) (h : UntilSpecial par special a t b) (hp : par tip=some a) :
    List.IsChain (fun x y=>F.parent x=some y) ((tip::t).map lab) := by
  obtain ⟨hm,H⟩:=labelled_ancestry_from_until_special F par special lab hPar a b t h
  obtain ⟨u,he⟩:=List.head?_eq_some_iff.mp hm
  rw [List.map_cons,he,List.isChain_cons_cons]
  exact ⟨hPar _ _ hp,he ▸ H⟩

def ordinal_chain_of_increasing_parent_list
    (F : AbstractOrdinalFIFO) (hI : ordinalInvariant F)
    (s : ℕ) (ls : List ℕ) (hL : ls.length=s+1)
    (hP : List.IsChain (fun x y=>F.parent y=some x) ls) : OrdinalAncestryChain F s where
  vertex := fun i=>ls.get ⟨i.val,hL.symm ▸ i.isLt⟩
  strictly := by
    intro i j hij
    have hInc : List.IsChain (· < ·) ls := hP.imp
      (fun x y he=>hI.2 y x he)
    have hPa : ls.Pairwise (· < ·) := List.isChain_iff_pairwise.mp hInc
    exact List.pairwise_iff_getElem.mp hPa i.val j.val (hL.symm ▸ i.isLt) (hL.symm ▸ j.isLt) hij
  parent := by
    intro j
    have hj : j.val+1<ls.length := by rw [hL]; exact Nat.succ_lt_succ j.isLt
    exact List.isChain_iff_getElem.mp hP j.val hj

def ordinal_mixed_suffix_of_tip_first
    (F : AbstractOrdinalFIFO) (hI : ordinalInvariant F)
    (s : ℕ) (backward : List ℕ) (hs : s+1≤backward.length)
    (hPath : List.IsChain (fun x y=>F.parent x=some y) backward) :
    OrdinalAncestryChain F s :=
  ordinal_chain_of_increasing_parent_list F hI s (backward.take (s+1)).reverse
    (by simp [List.length_take,Nat.min_eq_left hs])
    (List.isChain_reverse.mpr (hPath.take (s+1)))

theorem reduced_chain_interior_only_special_is_tip
    {I : Type*} (par : I→Option I) (special : I→Prop)
    (a b : I) (t : List I) (h : UntilSpecial par special a t b)
    (w : I) (hw : w∈t) (hS : special w) : w=b := by
  induction h with
  | stop x hx => exact List.mem_singleton.mp hw
  | more x y t z hX hp hT ih =>
    rcases List.mem_cons.mp hw with h | h
    · exact (hX (h ▸ hS)).elim
    · exact ih h

theorem reduced_ancestry_tip_first_sites_disjoint
    {I : Type*} (par child : I→Option I) (special : I→Prop)
    (hCouple : ∀ a b,¬special a→par b=some a→child a=some b)
    (tip tip' beg beg' z z' : I) (left right : List I)
    (hL : UntilSpecial par special beg left z)
    (hR : UntilSpecial par special beg' right z')
    (hLeft : par tip=some beg) (hRight : par tip'=some beg')
    (hTip : special tip) (hTip' : special tip') (hDifferent : tip≠tip')
    (w : I) (h₁ : w∈tip::left) (h₂ : w∈tip'::right) (hne : w≠z) (hne' : w≠z') : False := by
  by_cases hw : special w
  · have ha : w=tip := by
      rcases List.mem_cons.mp h₁ with h|h
      · exact h
      · exact (hne (reduced_chain_interior_only_special_is_tip par special beg z left hL w h hw)).elim
    have hb : w=tip' := by
      rcases List.mem_cons.mp h₂ with h|h
      · exact h
      · exact (hne' (reduced_chain_interior_only_special_is_tip par special beg' z' right hR w h hw)).elim
    exact hDifferent (ha.symm.trans hb)
  · have ha : w∈left := (List.mem_cons.mp h₁).resolve_left (fun h=>hw (h.symm ▸ hTip))
    have hb : w∈right := (List.mem_cons.mp h₂).resolve_left (fun h=>hw (h.symm ▸ hTip'))
    exact compressed_interiors_disjoint par child special hCouple beg beg' tip tip' z z' left right
      hL hR hLeft hRight hTip hTip' hDifferent w hw ha hb

#print axioms ordinal_mixed_suffix_of_tip_first
#print axioms reduced_ancestry_tip_first_sites_disjoint
end
end JSP960.CriticalQuery.FixedSample
