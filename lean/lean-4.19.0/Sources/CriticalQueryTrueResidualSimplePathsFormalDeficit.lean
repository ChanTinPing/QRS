module

public import TerminalDegreeMarkedPathDeficit
public import CriticalQueryTrueResidualSimplePathsThreeQueries
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset
open scoped Classical
noncomputable section

/-- Free vertices (the two seed-interior labels come first) own
their tested earlier edges. The other parent slots may be anchors,
but no formal incoming pair can consist of the two anchors. -/
inductive P3FormalParent where
  | anchor : Fin 2 → P3FormalParent
  | free : ℕ → P3FormalParent
  deriving DecidableEq

def p3ParentPresent (F : Finset ℕ) : P3FormalParent→Prop
  | .anchor _ => True
  | .free j => j∈F

def p3BackwardEdges (parents : ℕ→Finset P3FormalParent) (F : Finset ℕ) (i : ℕ) : ℕ :=
  ((parents i).filter (p3ParentPresent F)).card

theorem p3_short_rooted_deficit (parents : ℕ→Finset P3FormalParent) (F : Finset ℕ)
    (hF : F.Nonempty) (hCap : ∀ i∈F,(parents i).card≤2)
    (hEarlier : ∀ i ∈ F, ∀ j : ℕ, P3FormalParent.free j ∈ parents i → j < i)
    (hAnch : ∀ i∈F, ¬(P3FormalParent.anchor 0∈parents i ∧ P3FormalParent.anchor 1∈parents i)) :
    (∑ i∈F,p3BackwardEdges parents F i)≤2*F.card-1 := by
  apply short_rooted_birth_deficit F hF _ (fun i hi=>(card_filter_le _ _).trans (hCap i hi))
  let i := F.min' hF
  have hi := F.min'_mem hF
  have hp : ((parents i).filter (p3ParentPresent F))⊆{P3FormalParent.anchor 0,P3FormalParent.anchor 1} := by
    intro a ha
    obtain ⟨hp,hPresent⟩:=mem_filter.mp ha
    cases a with
    | anchor j => fin_cases j <;> simp
    | free j =>
      have hj : j∈F := hPresent
      exact ((not_lt_of_ge (F.min'_le j hj)) (hEarlier i hi j hp)).elim
  by_contra! h
  obtain ⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp h
  have haa := hp ha
  have hbb := hp hb
  simp only [mem_insert,mem_singleton] at haa hbb
  rcases haa with rfl|rfl <;> rcases hbb with rfl|rfl
  · exact hab rfl
  · exact hAnch i hi ⟨(mem_filter.mp ha).1,(mem_filter.mp hb).1⟩
  · exact hAnch i hi ⟨(mem_filter.mp hb).1,(mem_filter.mp ha).1⟩
  · exact hab rfl

def p3InitialParents : ℕ→Finset P3FormalParent
  | 0 => {.anchor 0}
  | 1 => {.free 0,.anchor 1}
  | _+2 => ∅

/-- The initial three path edges have the same earlier-parent
enumeration as the descendant resources. In particular a cut may
retain one or both interior labels without breaking the deficit. -/
theorem p3_initial_parent_chart :
    (∀ i,(p3InitialParents i).card≤2) ∧
    (∀ i j,P3FormalParent.free j∈p3InitialParents i → j < i) ∧
    (∀ i,¬(P3FormalParent.anchor 0∈p3InitialParents i ∧
      P3FormalParent.anchor 1∈p3InitialParents i)) := by
  constructor
  · intro i
    rcases i with _|_|i <;> simp [p3InitialParents]
  · constructor
    · intro i j h
      rcases i with _|_|i <;> simp_all [p3InitialParents]
    · intro i
      rcases i with _|_|i <;> simp [p3InitialParents]

end
end JSP960.TerminalDegreeAdaptive

