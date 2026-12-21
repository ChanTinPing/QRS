module

public import SATEnergyRestoredVariablePortSymbol
public import SATEnergyActualHistoryReassembly
public import SATEnergyFullPositiveWordPalm
@[expose] public section

/-! Coupled marked-word Palm measurement: the output marked colour is the
original selected literal's colour, on the same graft/selection history.
This turns an equality of whole-word marginals into the needed compatible
joint read (incoming edge colour, outgoing named word). -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
namespace Response.SATModel.EnergyBridge

theorem graftSelectedEdge_reassembled_ae :
    ∀ᵐ b ∂wholeStarLaw.prod wholeChildPrior.toMeasure,
      ∀ᵐ r ∂clauseLegalMeasure (appendedOppositeEdgeBare b),
        assembledHalf (actualAppendBare b)
          (decodeActualChildren (actualAppendBare b) (graftSelectedEdge b.1 b.2 r))=
        graftSelectedEdge b.1 b.2 r := by
  filter_upwards [graftSelectedEdge_law,
    actualAppendBare_quasiMeasurePreserving.ae actualHalf_reassemble] with b hG hS
  rw [← hG] at hS
  exact ae_of_ae_map (graftSelectedEdge_measurable b.1 b.2).aemeasurable hS

theorem restoredPositiveNamedColour_actual (d n : ℕ) (j : Fin (n+1)) :
    ∀ᵐ z ∂(wholeChildPrior.toMeasure.prod (piReport wholeChildPrior.toMeasure n)).prod wholeStarArm.toMeasure,
      ∀ᵐ r ∂clauseLegalMeasure (restoredBareOfLayer n z),
        atPortLabel (actualVariableNamedRead d (restoredLayerVarWorld n j (z,r),z.2.1+j.val)) =
        signedActualEdgeReport d ((restoredBareOfLayer n z,r),true) := by
  have hA := deletedInput_fromOrderedLayer_ae graftSelectedEdge_reassembled_ae n
  have hB := deletedInput_fromOrderedLayer_ae graftSelectedEdge_reread n
  filter_upwards [hA,hB] with z hRound hCut
  filter_upwards [hRound,hCut] with r hR hC
  let p := starFromLayer n (z.1.2,z.2)
  let e := z.1.1
  let q := appendOpposite p e
  let R := graftSelectedEdge p e r
  let π := (moveLastIndex j).symm
  have hS := actualHistoryReindex_restored_symbol d n (z.1.2,z.2) e j R hR
  rw [restoredLayerVarWorld_eq]
  change atPortLabel (actualVariableNamedRead d
    ((reindexOppStar q π,actualHistoryReindex q π R),z.2.1+j.val)) =
      signedActualEdgeReport d ((appendedOppositeEdgeBare (p,e),r),true)
  let hj : Fin (reindexOppStar q π).1.1 := j
  have hF := namedPositiveWord_label_at d (reindexOppStar q π) (actualHistoryReindex q π R) hj
  change atPortLabel (actualVariableNamedRead d
    ((reindexOppStar q π,actualHistoryReindex q π R),z.2.1+j.val)) =
      variablePortSymbol d true j.val (reindexOppStar q π,actualHistoryReindex q π R) at hF
  rw [hF,hS]
  have hh := variablePortSymbol_append_last d p e R
  change variablePortSymbol d true n (q,R)=_ at hh
  rw [hh]
  change literalAppendedEdgeTriple p e R=r at hC
  rw [hC]

#print axioms graftSelectedEdge_reassembled_ae
#print axioms restoredPositiveNamedColour_actual
end Response.SATModel.EnergyBridge
