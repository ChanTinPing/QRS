module

public import TrueFourCycleIndependentOffShortOriginalToDecorated
public import TrueFourCycleIndependentOffShortOriginalZeroCompatibility
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- A total table is convenient for the finite equivalence. Its value
off the admitted native roster is never read by the bounded pair sum. -/
def offShortRejectedFootprint {G : Graph} {T : Finset Offer} (e : CutEdge G) :
    OffShortNativeFootprintData G T :=
  { full := {0,1}, «local» := {0,1}, fullPaint := fun _=>0, localPaint := fun _=>0
    back := [], start := (e,{0})
    formal_card := by simp
    local_image := by simp
    full_image := by simp [offNativeBackwardNewLabels] }

theorem off_short_rejected_footprint_not_zero {G : Graph} {T : Finset Offer}
    (e : CutEdge G) : ¬ (offShortRejectedFootprint (T:=T) e).fullZero := by
  norm_num [OffShortNativeFootprintData.fullZero,offShortRejectedFootprint]

def offShortActualFootprintTable
    (N d k : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (W V : DegreeGateWord) :
    OffShortNativeFootprintData G (liveProposals (physicalCompleteOffers N) G) :=
  if hz : (e.val,(W,V),τ)∈degreeGateNativeMarkedSector N d W.length V.length (k+1) G then
    Classical.choose (Classical.choose_spec
      (off_short_original_native_marked_footprints N d W.length V.length k G base _ hz hSort))
  else offShortRejectedFootprint e

theorem off_short_actual_footprint_table_full
    (N d k : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (W V : DegreeGateWord)
    (hz : (e.val,(W,V),τ)∈degreeGateNativeMarkedSector N d W.length V.length (k+1) G) :
    let T := liveProposals (physicalCompleteOffers N) G
    let J := offNativeSelectedMarkLift N d W.length V.length (k+1) G base (e.val,(W,V),τ) hz
    let C := degreeGateLayers T (degreeGateCoverStart e.val.1 e.val.2 base) d
    let hs := degree_gate_tree_layers T _ (degree_gate_tree_start e.val.1 e.val.2 base) d
    let Q := offShortActualFootprintTable N d k G base τ e hSort W V
    Q.full=offShortFormalPairSupport C hs J.t J.u J.ht J.hu ∧ Q.fullPaint=C.φ := by
  intro T J C hs Q
  let h := off_short_original_native_marked_footprints N d W.length V.length k G base (e.val,(W,V),τ) hz hSort
  have hh := Classical.choose_spec (Classical.choose_spec h)
  refine ⟨?_,?_⟩
  · simpa only [Q,offShortActualFootprintTable,dite_eq_left hz,h,J,C,hs] using hh.2.2.2.1
  · simpa only [Q,offShortActualFootprintTable,dite_eq_left hz,h,J,C,hs] using hh.2.2.2.2.1

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
