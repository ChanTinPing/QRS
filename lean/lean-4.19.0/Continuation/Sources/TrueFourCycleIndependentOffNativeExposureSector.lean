module

public import TrueFourCycleIndependentOffBirthRepeats
public import TrueFourCycleIndependentOffFreshBothArmsPaintedSupport
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical
noncomputable section

def offExposeEndpoints (e : Edge) : Finset ℕ := {e.1,e.2}

/-- Read from the literal two exposing parents in the typed cover.
Only the common-prefix length and nesting test are supplied by the
original address pair partition; no extra formal labels are selected. -/
def offNativeExposureSector
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster)
    (tip trunk cutoff : ℕ) (nested : Bool) : OffSecondSector :=
  let e := degreeGateBirthParent t
  let f := degreeGateBirthParent u
  let L := degreeGateAncestralBirths S hs e (S.live t ht).1
  let R := degreeGateAncestralBirths S hs f (S.live u hu).1
  let U := degreeGateEdgeVertices (degreeGatePositiveSupport (L.toFinset∪R.toFinset))
  let A := offExposeEndpoints e
  let B := offExposeEndpoints f
  offSecondSector nested (decide ((A∩B).Nonempty))
    (decide (A.image S.φ=B.image S.φ))
    (decide (tip∈U.image S.φ)) (U.card-(U.image S.φ).card)
    ((L.length-trunk)+(R.length-trunk)) cutoff

/-- The native chronological single alias passes the exact fresh test.
The shared-anchor geometry and same painted focus are supplied by the
actual address/rim decoder, not by any stochastic independence. -/
theorem off_native_short_exposure_selected
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster)
    (tip trunk cutoff : ℕ) :
    let e := degreeGateBirthParent t
    let f := degreeGateBirthParent u
    let L := degreeGateAncestralBirths S hs e (S.live t ht).1
    let R := degreeGateAncestralBirths S hs f (S.live u hu).1
    let U := degreeGateEdgeVertices (degreeGatePositiveSupport (L.toFinset∪R.toFinset))
    let A := offExposeEndpoints e
    let B := offExposeEndpoints f
    (A∩B).Nonempty → A.image S.φ=B.image S.φ →
    tip∉U.image S.φ → U.card-(U.image S.φ).card=1 →
    (L.length-trunk)+(R.length-trunk)<cutoff →
    offNativeExposureSector S hs t u ht hu tip trunk cutoff false=.returnShort := by
  intro e f L R U A B hShared hSame hFresh hRepeat hLength
  unfold offNativeExposureSector
  exact (off_first_return_short_iff _ _ _ _ _ _ _).2
    ⟨rfl,decide_eq_true hShared,decide_eq_true hSame,hRepeat,decide_eq_false hFresh,hLength⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
