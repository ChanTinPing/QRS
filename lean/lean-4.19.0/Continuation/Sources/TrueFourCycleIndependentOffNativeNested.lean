module

public import TrueFourCycleIndependentOffNativeSingleAlias
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical
noncomputable section

/-- A nested pair is recognized by the actual marked occurrence on
the opposite ancestry, not by one *focus address* being a prefix
of the other. The latter would wrongly remove an empty-arm fork. -/
def offNativeNested
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster) : Bool :=
  let L := degreeGateAncestralBirths S hs (degreeGateBirthParent t) (S.live t ht).1
  let R := degreeGateAncestralBirths S hs (degreeGateBirthParent u) (S.live u hu).1
  decide (t∈R ∨ u∈L)

theorem off_native_fork_not_nested
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster) :
    offNativeNested S hs t u ht hu=false ↔
      t∉degreeGateAncestralBirths S hs (degreeGateBirthParent u) (S.live u hu).1 ∧
      u∉degreeGateAncestralBirths S hs (degreeGateBirthParent t) (S.live t ht).1 := by
  simp [offNativeNested, not_or]

def offOriginalMarkedSector
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster) (tip trunk cutoff : ℕ) :
    OffSecondSector :=
  offNativeExposureSector S hs t u ht hu tip trunk cutoff (offNativeNested S hs t u ht hu)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
