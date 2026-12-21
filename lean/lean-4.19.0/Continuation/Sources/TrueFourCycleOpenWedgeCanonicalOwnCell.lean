module

-- Source-only: literal true owner cell, no declared-effective or quantitative inputs.
public import TrueFourCycleOpenWedgePartitionIntegral
public import TrueFourCycleOpenWedgePoolCompleteness
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def nativeOpenWedgeCanonicalOwnCell (n : ℕ) (T : Offer) {L : ℕ}
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ := by
  classical
  let g := physicalCompleteGraph n
  let G := host g h
  let f := conePathClosure xs
  let os := seedDisabledCatalog (physicalCompleteOffers n) G T
  let q := nativeTerminalDepth n
  let phys : OfferType os≃Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
  let init (U : Offer) (hU : U∈os) : Eligible (f::G) U :=
    eligible_fake_cons_of_real G f U (seed_disabled_catalog_eligible _ _ _ U hU)
  exact if traceGood (nativeC4Strong n) 0 g h ∧ f∉G.toFinset then
    if hT : Eligible (f::G) T then
      (1/2:ℝ)*∑ p : OfferType os,∫ x,
        nativeOpenWedgeCellRawScore init T v (roots 0).val f ⟨L,xs⟩ phys p q
          (fun i=>openWedgeSeedRoot (2*q) hT (roots i)) t x
        ∂(PriorityClockLaw.clockMeasure clockMeasure)
    else 0
  else 0

theorem native_open_wedge_cell_not_valid_zero (n : ℕ) (T : Offer) {L : ℕ} (v : ℕ)
    (xs : Fin (L+1)↪ℕ) (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n))
    (hbad : ¬ (OpenWedgeChartCore.mk L xs).valid T (conePathClosure xs::host (physicalCompleteGraph n) h)
      v (roots 0).val (conePathClosure xs)) :
    nativeOpenWedgeCanonicalOwnCell n T v xs roots t h=0 := by
  unfold nativeOpenWedgeCanonicalOwnCell
  dsimp only
  split
  · split
    · simp [nativeOpenWedgeCellRawScore,hbad]
    · rfl
  · rfl

#print axioms native_open_wedge_cell_not_valid_zero

end
end JSP960.TrueFourCycle
