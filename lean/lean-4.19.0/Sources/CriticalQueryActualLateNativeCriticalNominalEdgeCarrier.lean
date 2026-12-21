module

public import CriticalQueryActualLateNativeCriticalNominalFromEdgeScale
@[expose] public section

/-! No multiplicity change between the actual sorted deletion-edge list and
the unoriented edges of the same physical terminal graph. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter
open JSP960.TerminalDegreeAdaptive JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

theorem native_physical_edgeFinset_card (n : ℕ) (g : Graph) (huniq : g.Nodup)
    (hCanon : ∀ e ∈ g, e.1<e.2 ∧ e.2<n) :
    (physicalSampleHost n g).edgeFinset.card=g.length := by
  let H := physicalSampleHost n g
  have hh (e : Edge) (he : e∈g.toFinset) : e.1<e.2 ∧ e.2<n :=
    hCanon e (List.mem_toFinset.mp he)
  let f (e : Edge) (he : e∈g.toFinset) : Sym2 (Fin n) :=
    s(⟨e.1,(hh e he).1.trans (hh e he).2⟩, ⟨e.2,(hh e he).2⟩)
  have hCard : g.toFinset.card=H.edgeFinset.card := by
    apply Finset.card_bij f
    · intro e he
      rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
      change e.1≠e.2 ∧ ((e.1,e.2)∈g ∨ (e.2,e.1)∈g)
      exact ⟨(hh e he).1.ne,Or.inl (List.mem_toFinset.mp he)⟩
    · intro a ha b hb hab
      obtain h|h := Sym2.eq_iff.mp hab
      · exact Prod.ext (congrArg Fin.val h.1) (congrArg Fin.val h.2)
      · have h1 : a.1=b.2 := congrArg Fin.val h.1
        have h2 : a.2=b.1 := congrArg Fin.val h.2
        have hb' := (hh b hb).1
        have ha' := (hh a ha).1
        omega
    · intro b hb
      refine Sym2.inductionOn b ?_ hb
      intro x y hxy
      rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet] at hxy
      change x.val≠y.val ∧ ((x.val,y.val)∈g ∨ (y.val,x.val)∈g) at hxy
      rcases hxy.2 with h|h
      · refine ⟨(x.val,y.val),List.mem_toFinset.mpr h,?_⟩
        exact Sym2.eq_iff.mpr (Or.inl ⟨rfl,rfl⟩)
      · refine ⟨(y.val,x.val),List.mem_toFinset.mpr h,?_⟩
        exact Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)
  rw [←hCard,List.toFinset_card_of_nodup huniq]

/-- The common edge-count coordinate equals the literal list length
in the original exact priority scan. -/
theorem native_terminal_edges_eq_literal_length (n : ℕ) (z : OriginalRank n) :
    nativeActualTerminalEdges n z=((literalDeletionTerminal n z).length:ℝ) := by
  unfold nativeActualTerminalEdges
  change ((physicalSampleHost n (literalDeletionTerminal n z)).edgeFinset.card:ℝ)=_
  exact_mod_cast native_physical_edgeFinset_card n (literalDeletionTerminal n z)
    (scan_nodup _ _ (completeInitial_nodup n)) (fun e he=>by
      have hP : e∈physicalCompleteGraph n := mem_of_mem_scan _ _ he
      exact (completeInitial_mem n e.1 e.2).mp hP)

#print axioms native_terminal_edges_eq_literal_length
end
end JSP960.CriticalQuery.FixedSample

