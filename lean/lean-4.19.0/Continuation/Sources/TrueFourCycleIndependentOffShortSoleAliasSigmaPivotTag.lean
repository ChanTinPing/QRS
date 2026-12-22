module

public import TrueFourCycleIndependentOffShortSoleAliasCompactLabelLine
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def offShortAliasSigmaLexEdges (σ : Offer) : Finset (Lex Edge) :=
  (faceEdges σ).map toLex.toEmbedding

theorem off_short_alias_sigma_lex_edges_card (σ : Offer) :
    (offShortAliasSigmaLexEdges σ).card = 3 := by
  rw [offShortAliasSigmaLexEdges, Finset.card_map, faceEdges_card]

/-- The σ pivot is one of the three true edges of the recovered
physical face. A bounded finite tag pays it instead of allowing
an extra labeled vertex slot. -/
def offShortAliasSigmaPivotCode (σ : Offer) (e : Edge) (he : e∈faceEdges σ) : Fin 3 :=
  ((offShortAliasSigmaLexEdges σ).orderIsoOfFin (off_short_alias_sigma_lex_edges_card σ)).symm
    ⟨toLex e, Finset.mem_map.mpr ⟨e,he,rfl⟩⟩

theorem off_short_alias_sigma_pivot_injective (σ : Offer)
    (e f : Edge) (he : e∈faceEdges σ) (hf : f∈faceEdges σ)
    (h : offShortAliasSigmaPivotCode σ e he=offShortAliasSigmaPivotCode σ f hf) : e=f := by
  unfold offShortAliasSigmaPivotCode at h
  have hEq := ((offShortAliasSigmaLexEdges σ).orderIsoOfFin
    (off_short_alias_sigma_lex_edges_card σ)).symm.injective h
  exact toLex.injective (congrArg Subtype.val hEq)

/-- σ is reconstructed from the first ordered labels of either
template. The marked third label z is separate from the σ extension
slot in the common-exit case. -/
theorem off_short_alias_sigma_reconstruct
    (σ σ' : Offer) (x s t w : ℕ) (exit : Bool)
    (h : faceVerts σ=if exit then {x,s,w} else {x,s,t})
    (h' : faceVerts σ'=if exit then {x,s,w} else {x,s,t}) : σ=σ' :=
  offer_eq_of_verts_eq (h.trans h'.symm)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
