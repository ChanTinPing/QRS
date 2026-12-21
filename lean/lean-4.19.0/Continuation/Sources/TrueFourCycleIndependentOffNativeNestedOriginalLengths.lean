module

public import TrueFourCycleIndependentOffNativeNestedBothActualTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The actual native sector has no hidden shared-index parameter
in the nested cell: it is exactly the length of the earlier word. -/
theorem off_native_nested_left_literal_lengths
    (N d l r k : ℕ) (G : Graph) (z : DegreeGateHostMarkedObject)
    (hz : z∈offNativeNestedLeftRoster N d l r k G) :
    l<r ∧ k=l := by
  obtain ⟨hNative,f,R,hNest⟩ := Finset.mem_filter.mp hz
  obtain ⟨_,_,hX⟩ := Finset.mem_biUnion.mp hNative
  obtain ⟨⟨m,n⟩,hmn,rfl⟩ := Finset.mem_image.mp hX
  obtain ⟨_,_,_,hL,hR,hCut⟩ := Finset.mem_filter.mp hmn
  change n.1=m.1++(m.2,f)::R at hNest
  have hLen := congrArg List.length hNest
  rw [hR,List.length_append,List.length_cons,hL] at hLen
  have hSame := off_native_nested_left_shared_index m.1 n.1 ⟨m.2,f,R,hNest⟩
  rw [hL] at hSame
  refine ⟨by omega,?_⟩
  by_cases h : k<l
  · exact ((Nat.lt_irrefl k) ((hCut k).mp ((hSame k).mpr h))).elim
  · by_cases h' : l<k
    · exact ((Nat.lt_irrefl l) ((hSame l).mp ((hCut l).mpr h'))).elim
    · omega

theorem off_native_nested_right_literal_lengths
    (N d l r k : ℕ) (G : Graph) (z : DegreeGateHostMarkedObject)
    (hz : z∈offNativeNestedRightRoster N d l r k G) :
    l<r ∧ k=l := by
  rw [off_native_nested_right_roster_is_swap] at hz
  obtain ⟨w,hw,_⟩ := Finset.mem_map.mp hz
  exact off_native_nested_left_literal_lengths N d l r k G w hw

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
