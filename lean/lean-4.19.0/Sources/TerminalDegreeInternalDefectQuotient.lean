module

public import TerminalDegreeShortQuotient
public import Mathlib.Logic.Relation
@[expose] public section

/-! Exact long first-defect quotient in physical role language.  Ordinary
edges are directed from an older parent to its free child; the separately
tested edge is an actual extra, not a third edge inferred from a triangle. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset Relation JSP960.RemovalTerminalLaw
noncomputable section

theorem degree_internal_defect_proper_exposed
    {X : Type*} [Fintype X] [DecidableEq X]
    (R : Finset X) (E : Finset (X×X)) (mark : X×X) (F : Finset X)
    (hF : F⊆univ \ R) (hProper : F≠univ \ R)
    (hFreeChild : ∀ e∈E,e.2∉R)
    (hRow : ∀ v∉R,#({e∈E | e.2=v})≤2)
    (hReach : ∀ v∉R,∃ a, (a=mark.1 ∨ a=mark.2) ∧
      ReflTransGen (fun x y=>(y,x)∈E) a v) :
    (exposedTestEdges (insert mark E) R F).card≤2*F.card := by
  classical
  let H := exposedTestEdges E R F
  let d (v : X) := #({e∈H | e.2=v})
  have hMap (e : X×X) (he : e∈H) : e.2∈F :=
    (mem_union.mp (mem_filter.mp he).2.2).resolve_left (hFreeChild e (mem_filter.mp he).1)
  have hCount : H.card=∑ v∈F,d v := card_eq_sum_card_fiberwise hMap
  have hDS (v : X) : {e∈H | e.2=v}⊆{e∈E | e.2=v} := by
    intro e he
    obtain ⟨hH,heq⟩:=mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp hH).1,heq⟩
  have hD (v : X) (hv : v∈F) : d v≤2 :=
    (card_le_card (hDS v)).trans (hRow v (mem_sdiff.mp (hF hv)).2)
  have hSum : H.card≤2*F.card := by
    rw [hCount]
    calc
      _≤∑ _v∈F,2 := sum_le_sum hD
      _=_ := by simp [mul_comm]
  have hI : exposedTestEdges (insert mark E) R F =
      if mark.1∈R∪F ∧ mark.2∈R∪F then insert mark H else H := by
    unfold exposedTestEdges
    exact filter_insert _ _ _
  by_cases hm : mark.1∈R∪F ∧ mark.2∈R∪F
  · rw [hI,ite_eq_left hm]
    apply Classical.byContradiction
    intro hBad
    have hOrd : H.card=2*F.card := by
      have h := card_insert_le mark H
      have hlt := Nat.lt_of_not_ge hBad
      omega
    have hExact (v : X) (hv : v∈F) : d v=2 := by
      have hs := sum_erase_add F d hv
      have hc := card_erase_add_one hv
      have hRem : (∑ w∈F.erase v,d w)≤2*(F.erase v).card := by
        calc
          _≤∑ _w∈F.erase v,2 := sum_le_sum (fun a ha=>hD a (mem_of_mem_erase ha))
          _=_ := by simp [mul_comm]
      have hV := hD v hv
      omega
    have hClosed (v u : X) (hv : v∈R∪F) (hE : (u,v)∈E) : u∈R∪F := by
      have hvF := (mem_union.mp hv).resolve_left (hFreeChild _ hE)
      have hA := hExact v hvF
      have hB := hRow v (hFreeChild _ hE)
      have hEq : {e∈H | e.2=v}={e∈E | e.2=v} :=
        eq_of_subset_of_card_le (hDS v) (by change _≤d v; omega)
      have hm : (u,v)∈{e∈E | e.2=v} := mem_filter.mpr ⟨hE,rfl⟩
      rw [←hEq] at hm
      exact (mem_filter.mp (mem_filter.mp hm).1).2.1
    apply hProper
    refine Subset.antisymm hF ?_
    intro v hv
    have hvR := (mem_sdiff.mp hv).2
    obtain ⟨a,ha,hP⟩:=hReach v hvR
    have haU : a∈R∪F := by rcases ha with rfl|rfl; exact hm.1; exact hm.2
    have hvU : v∈R∪F := by
      clear hv hvR
      induction hP with
      | refl => exact haU
      | tail _ hEdge ih => exact hClosed _ _ ih hEdge
    exact (mem_union.mp hvU).resolve_left hvR
  · rwa [hI,ite_eq_right hm]

#print axioms degree_internal_defect_proper_exposed
end
end JSP960.TerminalDegreeAdaptive
