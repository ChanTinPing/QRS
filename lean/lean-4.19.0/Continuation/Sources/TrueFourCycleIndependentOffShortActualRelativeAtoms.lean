module

public import TrueFourCycleIndependentOffShortActualRelativeWordBank
public import TrueFourCycleIndependentOffShortTableRawCard
public import TrueFourCycleIndependentOffShortNativeInjectiveRelativeDebt
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Specialize the exact original ordered length cell to the true
native sector used by 9b1ccb48, preserving its full paint deficit
and both literal clock-cone exclusions. -/
theorem off_short_actual_ordered_relative_atoms
    (N d k B L J a b : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (z : DegreeGateHostMarkedObject)
    (hz : z∈offShortActualOrderedLengthCell N d k B L J a b G base τ e hSort) :
    ∃ hz' : z∈degreeGateNativeMarkedSector N d (k+1+a) (k+1+b) (k+1) G,
    let T := liveProposals (physicalCompleteOffers N) G
    let M := offNativeSelectedMarkLift N d (k+1+a) (k+1+b) (k+1) G base z hz'
    let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
    let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
    let U := offShortFormalPairSupport C hs M.t M.u M.ht M.hu
    U.card-(U.image C.φ).card=0 ∧ offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2 := by
  obtain ⟨hzU,hW,hV⟩ := Finset.mem_filter.mp hz
  obtain ⟨hr,ht,hA,_,hNN,hZero⟩ :=
    off_short_literal_ordered_union_read N d k B L J G base τ e hSort he z hzU
  have hDist := off_short_actual_zero_table_nondiagnonal N d k G base τ e hSort
    z.2.1.1 z.2.1.2 hZero
  rcases z with ⟨r,⟨W,V⟩,t⟩
  dsimp only at hr ht hA hW hV hNN hZero hDist
  subst r
  subst t
  have hSec := off_short_admitted_words_in_literal_sector N d k G e.val τ W V he hA hDist
  refine ⟨by simpa only [hW,hV] using hSec,?_⟩
  revert hW hV
  generalize hW' : W.length = l at hSec
  generalize hV' : V.length = r at hSec
  intro hW hV
  have hh := off_short_actual_footprint_table_full N d k G base τ e hSort W V
    (by simpa only [hW',hV'] using hSec)
  refine ⟨?_,hNN⟩
  unfold OffShortNativeFootprintData.fullZero at hZero
  rw [hh.1,hh.2] at hZero
  subst_vars
  exact hZero

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
