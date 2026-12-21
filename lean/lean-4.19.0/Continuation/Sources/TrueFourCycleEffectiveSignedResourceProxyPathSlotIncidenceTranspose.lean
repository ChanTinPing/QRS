module

public import TrueFourCycleEffectiveSignedResourceProxyPathGlobalFromRoster
public import TrueFourCycleRawProxyPhysicalRows
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- The exact physical sums used in the proxy current row are the
same literal triangle-role slots used in the native clocks. This
does not impose equal values on the three source slots. -/
theorem effective_proxy_physical_slot_incidence_transpose
    (g : Graph) (T : Finset Offer) (hw : ∀ j∈T,Eligible g j)
    (f : CutEdge g→CutFace T→ℝ) :
    (∑ e,∑ q∈(physicalCatalog g T hw).offers e,f e q) =
      ∑ q : CutFace T,∑ i : Fin 3,f (rawProxyPhysicalIncidence g T hw q i) q := by
  classical
  rw [effective_proxy_physical_incidence_transpose]
  apply sum_congr rfl
  intro q _
  let e := rawProxyPhysicalIncidence g T hw q
  let em : Fin 3↪CutEdge g := ⟨e,raw_proxy_physical_incidence_injective g T hw q⟩
  have hE : (univ : Finset (Fin 3)).map em=physicalFace g T hw q := by
    ext x
    rw [mem_map,mem_physicalFace,mem_faceEdges]
    constructor
    · rintro ⟨i,_,hi⟩
      exact (raw_proxy_physical_incidence_iff g T hw x q).mpr ⟨i,hi⟩
    · intro hx
      obtain ⟨i,hi⟩ := (raw_proxy_physical_incidence_iff g T hw x q).mp hx
      exact ⟨i,mem_univ _,hi⟩
  rw [←hE,sum_map]
  rfl

#print axioms effective_proxy_physical_slot_incidence_transpose
end
end JSP960.TrueFourCycle
