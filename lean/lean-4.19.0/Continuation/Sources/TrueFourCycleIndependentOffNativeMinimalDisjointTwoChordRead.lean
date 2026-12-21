module

public import TrueFourCycleIndependentOffNativeMinimalDisjointTwoChordMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Decode the other physical spoke using the very same paid-label
embedding. No new choice of prefix, rank, or graph is made. -/
theorem off_native_actual_paid_second_chord {N s : ℕ}
    (P : ℕ→Option (ℕ×Bool)) (G : Graph) (I : DegreeGatePlanLabels N s)
    (x : Edge) (u v : ℕ) (hUV : u≠v)
    (hI : I∈degreeGatePaidPrefixRoster P x G)
    (hu : u∈(univ : Finset (Fin (s+2))).image (fun j=>(I j).val))
    (hv : v∈(univ : Finset (Fin (s+2))).image (fun j=>(I j).val))
    (hLive : canonicalEdge u v∈G)
    (hTwo : canonicalEdge u v≠canonicalEdge (degreeAuxFill I x.1) (degreeAuxFill I x.2))
    (hOutside : canonicalEdge u v∉degreeAuxPhysicalMotif
      (degreeGateSlotTemplate (degreeGateSymbolicParents P s)) I) :
    ∃ y : Edge,y.1<y.2 ∧ y.2<s+2 ∧ y≠x ∧
      y∉degreeGateSlotTemplate (degreeGateSymbolicParents P s) ∧
      I∈offNativeTwoChordPaidPrefixRoster P x y G := by
  classical
  obtain ⟨i,_,hi⟩ := mem_image.mp hu
  obtain ⟨j,_,hj⟩ := mem_image.mp hv
  have hij : i.val≠j.val := by
    intro h
    have he : i=j := Fin.ext h
    exact hUV (hi.symm.trans (he ▸ hj))
  let y := canonicalEdge i.val j.val
  have hy : y.1<y.2 ∧ y.2<s+2 := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨by simpa [y,canonicalEdge,min_eq_left h.le,max_eq_right h.le] using h,
        by simp [y,canonicalEdge,max_eq_right h.le]⟩
    · exact ⟨by simpa [y,canonicalEdge,min_eq_right h.le,max_eq_left h.le] using h,
        by simp [y,canonicalEdge,max_eq_left h.le]⟩
  have he : canonicalEdge (degreeAuxFill I y.1) (degreeAuxFill I y.2)=canonicalEdge u v := by
    change degreeGatePaintEdge (degreeAuxFill I) (canonicalEdge i.val j.val)=canonicalEdge u v
    rw [degree_gate_paint_comm_canonical]
    simp [degreeAuxFill,i.isLt,j.isLt,hi,hj]
  refine ⟨y,hy.1,hy.2,?_,?_,?_⟩
  · intro h
    exact hTwo (h ▸ he.symm)
  · intro hy'
    exact hOutside (mem_image.mpr ⟨y,hy',he⟩)
  · exact mem_filter.mpr ⟨hI,he.symm ▸ hLive⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
