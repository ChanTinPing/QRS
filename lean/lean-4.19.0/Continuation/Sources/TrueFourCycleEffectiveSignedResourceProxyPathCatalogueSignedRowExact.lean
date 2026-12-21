module

public import TrueFourCycleEffectiveSignedResourceProxyPathCatalogueActualSlots
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Actual
open scoped Classical BigOperators
noncomputable section

/-- Exact signed current row, without summing absolute values over
candidate slots. This is the order required by the proxy hSigned. -/
theorem effective_proxy_catalogue_signed_slot_row_exact
    (g : Graph) (T : Finset Offer) (hw : ∀ j∈T,Eligible g j)
    (e : CutEdge g) (f : CutFace T→ℝ) (F : CutFace T→Fin 3→ℝ)
    (hF : ∀ q i,rawProxyPhysicalIncidence g T hw q i=e→F q i=f q) :
    rawProxySlotRow (rawProxyPhysicalIncidence g T hw) F e =
      ∑ q∈(physicalCatalog g T hw).offers e,f q := by
  classical
  unfold rawProxySlotRow
  refine sum_bij (fun z _=>z.1) ?_ ?_ ?_ ?_
  · intro z hz
    have hE := (mem_filter.mp hz).2
    apply (mem_physicalCatalog g T hw z.1 e).mpr
    apply mem_faceEdges.mpr
    exact (raw_proxy_physical_incidence_iff g T hw e z.1).mpr ⟨z.2,hE⟩
  · rintro ⟨q,i⟩ hi ⟨q',i'⟩ hi' h
    change q=q' at h
    subst q'
    have hj := raw_proxy_physical_incidence_injective g T hw q
      ((mem_filter.mp hi).2.trans ((mem_filter.mp hi').2.symm))
    exact Prod.ext rfl hj
  · intro q hq
    have hE := mem_faceEdges.mp ((mem_physicalCatalog g T hw q e).mp hq)
    obtain ⟨i,hi⟩ := (raw_proxy_physical_incidence_iff g T hw e q).mp hE
    exact ⟨(q,i),mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  · intro z hz
    exact hF z.1 z.2 (mem_filter.mp hz).2

#print axioms effective_proxy_catalogue_signed_slot_row_exact
end
end JSP960.TrueFourCycle
