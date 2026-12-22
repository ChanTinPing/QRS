module

public import TrueFourCycleFreshShortPhysicalRawLabels
public import TrueFourCycleIndependentOffFreshActualExhaustPortSuffix
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.BookJointSurvival JSP960.RemovalProcess
noncomputable section

theorem off_fresh_short_physical_link_symm (G : Graph) (u a b : ℕ)
    (h : offFreshPhysicalLink G u a b) : offFreshPhysicalLink G u b a := by
  rcases h with ⟨hne,ha,hb,hsa,hsb,he⟩
  exact ⟨Ne.symm hne,hb,ha,hsb,hsa,by simpa only [edge_comm b a] using he⟩

/-- The two positive arm reads are kept in actual chronological order
until their common terminal label is present. Only the copy of the
meeting label on the second arm is dropped. -/
theorem off_fresh_short_join_real_arms (G : Graph) (u z : ℕ) (L R : List ℕ)
    (hL : (L++[z]).IsChain (offFreshPhysicalLink G u))
    (hR : (R++[z]).IsChain (offFreshPhysicalLink G u)) :
    (L++z::R.reverse).IsChain (offFreshPhysicalLink G u) := by
  have hRev : (R++[z]).reverse.IsChain (offFreshPhysicalLink G u) :=
    List.isChain_reverse.mpr (hR.imp (fun a b h => off_fresh_short_physical_link_symm G u a b h))
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append] at hRev
  exact List.isChain_split.mpr ⟨hL,hRev⟩

theorem off_fresh_short_join_end_labels (L R : List ℕ) (z : ℕ)
    (x y : ℕ) (hL : (L++[z]).head?=some x) (hR : (R++[z]).head?=some y) :
    (L++z::R.reverse).head?=some x ∧ (L++z::R.reverse).getLast?=some y := by
  constructor
  · cases L <;> simpa using hL
  · rw [List.getLast?_append_cons]
    have hEq : z::R.reverse=(R++[z]).reverse := by simp [List.reverse_append]
    rw [hEq,List.getLast?_reverse]
    exact hR

end
end JSP960.TrueFourCycle
