module

public import BookPrivateCavitySameMStaticTrueDegreeGatePathFubini
public import BookPrivateCavitySameMStaticTrueDegreeGatePhysicalPaidCases
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedSingle
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def DegreeGateStrictCone (p : DegreeGateWordOffer) (w : DegreeGateWord) : Prop :=
  ∃ e : Edge,List.IsPrefix (p.1++[(p.2,e)]) w

def DegreeGateClockCone (p q : DegreeGateWordOffer) : Prop :=
  p=q ∨ DegreeGateStrictCone p q.1

theorem degree_gate_cone_common (p q x : DegreeGateWordOffer)
    (hp : DegreeGateClockCone p x) (hq : DegreeGateClockCone q x) :
    p=q ∨ DegreeGateStrictCone p q.1 ∨ DegreeGateStrictCone q p.1 := by
  rcases hp with rfl|⟨e,he⟩
  · rcases hq with rfl|hq
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hq)
  rcases hq with rfl|⟨f,hf⟩
  · exact Or.inr (Or.inl ⟨e,he⟩)
  rcases lt_trichotomy p.1.length q.1.length with hL|hEq|hR
  · have h := List.prefix_of_prefix_length_le he ((List.prefix_append _ _).trans hf) (by simp; omega)
    exact Or.inr (Or.inl ⟨e,h⟩)
  · have hpq := List.prefix_of_prefix_length_le he hf (by simp [hEq])
    have hE := hpq.eq_of_length (by simp [hEq])
    have hPair := List.append_inj' hE (by simp [hEq])
    exact Or.inl (Prod.ext hPair.1 (congrArg Prod.fst (List.cons.inj hPair.2).1))
  · have h := List.prefix_of_prefix_length_le hf ((List.prefix_append _ _).trans he) (by simp; omega)
    exact Or.inr (Or.inr ⟨f,h⟩)

/-- Off-path roots at visited calls are incomparable under the actual
occurrence address. Consequently their entire raw coordinate cubes are
disjoint, not merely their first-priority coordinates. -/
theorem degree_gate_marked_off_path_cones_disjoint
    (U P : Finset DegreeGateWordOffer) (W : Finset DegreeGateWord)
    (hAnc : ∀ p∈U,∀ w∈W,DegreeGateStrictCone p w→p∈P) :
    ∀ p∈U.filter (fun q=>q.1∈W∧q∉P),∀ q∈U.filter (fun q=>q.1∈W∧q∉P), p≠q→
      Disjoint ({x | DegreeGateClockCone p x}:Set DegreeGateWordOffer)
        {x | DegreeGateClockCone q x} := by
  intro p hp q hq hne
  apply Set.disjoint_left.mpr
  intro x hPx hQx
  rcases degree_gate_cone_common p q x hPx hQx with h|h|h
  · exact hne h
  · exact (mem_filter.mp hp).2.2 (hAnc p (mem_filter.mp hp).1 q.1 (mem_filter.mp hq).2.1 h)
  · exact (mem_filter.mp hq).2.2 (hAnc q (mem_filter.mp hq).1 p.1 (mem_filter.mp hp).2.1 h)

/-- The selected root clocks are not in any off-path subtree cube. -/
theorem degree_gate_marked_off_path_cones_avoid_selected
    (U P : Finset DegreeGateWordOffer) (W : Finset DegreeGateWord)
    (hAnc : ∀ p∈U,∀ w∈W,DegreeGateStrictCone p w→p∈P)
    (hSelected : ∀ q∈P,q.1∈W) :
    ∀ p∈U.filter (fun q=>q.1∈W∧q∉P),∀ q∈P,¬DegreeGateClockCone p q := by
  intro p hp q hq h
  rcases h with rfl|h
  · exact (mem_filter.mp hp).2.2 hq
  · exact (mem_filter.mp hp).2.2 (hAnc p (mem_filter.mp hp).1 q.1 (hSelected q hq) h)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
