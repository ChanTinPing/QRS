module

public import TrueFourCycleIndependentOffShortRootwiseReadoutDebts
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Actual original root row, reindexed at its true common-depth k.
This is the literal signed coefficient, with no factor 2 until the
one-orientation roster has been accounted for separately. -/
theorem off_short_original_row_readout_at_depth
    (N d k B L J : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) (dial : ℝ) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ a∈T,Eligible G a := fun _ h=>(mem_filter.mp h).2
    let data := offShortActualFootprintTable N d k G base τ e hSort
    let X := offShortNativeRawFibre k (fun W V=>offShortOriginalAdmitted T e.val d k τ W V ∧
      OffShortInjectiveNativeWindow B L J k W V ∧ (data W V).fullZero)
    let Y := {x : OffShortPortDecorated hw e k // offShortPortWindowZero e d k B L J τ data
      (offShortIndexedForget e k (offShortPortDecoratedEquiv hw e k x))}
    ∀ [Fintype X] [Fintype Y],
      let φ (z : X) := degreeGateNativeMarkedCoefficient N d G 1 dial (e.val,z.val,τ)
      let E := offShortOriginalToDecoratedEquiv hw e d k B L J τ data
      (∑ z : X,φ z)=∑ p : Y,φ (E.symm p) := by
  intro T hw data X Y I₁ I₂ φ E
  exact off_short_original_actual_weighted_ports N d k B L J G base τ e hSort φ

/-- Sum the real substitutions over the true depth roster before
taking any absolute value. The admitted finite domains and each
finite coefficient remain attached to their common depth. -/
theorem off_short_original_row_readout_all_depths
    (J : ℕ) (raw decorated : ℕ→ℝ)
    (h : ∀ k∈range J,raw k=decorated k) :
    (∑ k∈range J,raw k) = ∑ k∈range J,decorated k :=
  Finset.sum_congr rfl h

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
