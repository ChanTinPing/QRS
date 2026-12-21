module

public import TrueFourCycleIndependentOffShortSoleAliasOldTipClosingEdge
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- If the two lifted meeting labels are born only in the terminal
triangles, every supported physical edge touching their common
label comes either from one of those births or from an inherited
part containing that label. The no-inherited-contact test is explicit:
one paint alias does not imply it for an empty arm. -/
theorem off_short_sole_alias_finish_incidence
    (x y a b : ℕ) (A A₀ : Finset Edge) (τL τR : Offer)
    (hA : A=A₀∪faceEdges τL∪faceEdges τR)
    (h₀ : ∀ w,edge y w∉A₀)
    (hL : faceEdges τL={edge x y,edge x a,edge y a})
    (hR : faceEdges τR={edge x y,edge x b,edge y b})
    (hxy : x≠y) (hya : y≠a) (hyb : y≠b) :
    ∀ w,edge y w∈A→w=x∨w=a∨w=b := by
  intro w hw
  rw [hA,Finset.mem_union,Finset.mem_union] at hw
  rcases hw with (hw|hw)|hw
  · exact (h₀ w hw).elim
  · rw [hL] at hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with hw|hw|hw
    · rcases edge_eq_iff.mp hw with h|h
      · exact (hxy h.1.symm).elim
      · exact Or.inl h.2
    · rcases edge_eq_iff.mp hw with h|h
      · exact (hxy h.1.symm).elim
      · exact (hya h.1).elim
    · rcases edge_eq_iff.mp hw with h|h
      · exact Or.inr (Or.inl h.2)
      · exact (hya h.1).elim
  · rw [hR] at hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with hw|hw|hw
    · rcases edge_eq_iff.mp hw with h|h
      · exact (hxy h.1.symm).elim
      · exact Or.inl h.2
    · rcases edge_eq_iff.mp hw with h|h
      · exact (hxy h.1.symm).elim
      · exact (hyb h.1).elim
    · rcases edge_eq_iff.mp hw with h|h
      · exact Or.inr (Or.inr h.2)
      · exact (hyb h.1).elim

/-- No change to the original summand when partitioning by membership
in the entire painted positive footprint. The two mathematical prices
are intentionally kept separate. -/
theorem off_short_sole_alias_full_footprint_split {I : Type*}
    (A : Finset I) (tip : I→ℕ) (enrolled : I→Finset ℕ) (w : I→ℝ) :
    (∑ i∈A,w i) =
      (∑ i∈A.filter (fun i=>tip i∉enrolled i),w i)+
      (∑ i∈A.filter (fun i=>tip i∈enrolled i),w i) := by
  simp only [Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : tip i∈enrolled i <;> simp [h]

end
end JSP960.TrueFourCycle
