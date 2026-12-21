module

public import TrueFourCycleIndependentOffNativeMinimalDisjointNewAncestorSlot
public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartSharedAt
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

private theorem off_native_ancestry_top_or_root
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C) (e : Edge) (he : e∈C.graph) :
    ((degreeGateAncestralBirths C hs e he).getLast?.map Offer.c).getD 1=e.2 := by
  by_cases h : e=(0,1)
  · subst e
    simp [degreeGateAncestralBirths]
  · let q := degreeGateBirthOf hs e he h
    have H := degree_gate_birth_of_spec hs e he h
    have hQ : q∈C.roster := H.1
    have hC : degreeGateBirthChild q e := H.2
    rw [off_native_actual_known_child_ancestry C hs q hQ e he hC]
    simp [degree_gate_child_top q e hC]

/-- Both actual exits at the last shared birth have the same
formal top, even when the outgoing focus edges differ. At k=0
this reduces to the initial root top 1, so no artificial common
birth is inserted. -/
theorem off_native_actual_common_exit_same_top
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (s t e f : Edge) (hs₀ : s∈C.graph) (ht₀ : t∈C.graph) (he : e∈C.graph) (hf : f∈C.graph)
    (A B : List (Offer×Edge)) (hA : OffShortAtlasArm C s A e) (hB : OffShortAtlasArm C t B f)
    (k : ℕ) (hS : (degreeGateResourceAddress C hs s hs₀).length=k)
    (hT : (degreeGateResourceAddress C hs t ht₀).length=k)
    (hCut : ∀ i<k,DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) i) :
    s.2=t.2 := by
  let L := degreeGateAncestralBirths C hs s hs₀
  let R := degreeGateAncestralBirths C hs t ht₀
  let T := C.roster.image C.physical
  have hTyped : degreeGateTyped C T := fun q hq=>mem_image_of_mem _ hq
  have hL : L.length=k := (degree_gate_chart_word_length C hs T hTyped s hs₀).symm.trans hS
  have hR : R.length=k := (degree_gate_chart_word_length C hs T hTyped t ht₀).symm.trans hT
  have hExt : L=R := by
    apply List.ext_getElem
    · exact hL.trans hR.symm
    · intro i hi hj
      have hk : i<k := hL ▸ hi
      have hAt := degree_gate_chart_share_ancestor_at C hs e f he hf i (hCut i hk)
      rw [off_native_actual_atlas_ancestry_append C hs s e A hA hs₀ he,
        off_native_actual_atlas_ancestry_append C hs t f B hB ht₀ hf] at hAt
      change (L++A.map Prod.fst)[i]?=(R++B.map Prod.fst)[i]? at hAt
      rw [List.getElem?_append_left hi,List.getElem?_append_left hj,
        List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at hAt
      exact Option.some.inj hAt
  rw [←off_native_ancestry_top_or_root C hs s hs₀,
    ←off_native_ancestry_top_or_root C hs t ht₀]
  exact congrArg (fun l : List Offer => ((l.getLast?).map Offer.c).getD 1) hExt

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
