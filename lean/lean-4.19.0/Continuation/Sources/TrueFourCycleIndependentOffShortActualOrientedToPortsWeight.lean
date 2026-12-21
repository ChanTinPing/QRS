module

public import TrueFourCycleIndependentOffShortActualOrientationRawEquiv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_short_actual_oriented_to_ports_weight
    (N d k B L J : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (b : ℝ) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
    let data := offShortActualFootprintTable N d k G base τ e hSort
    let Y := {x : OffShortPortDecorated hw e k // offShortPortWindowZero e d k B L J τ data
      (offShortIndexedForget e k (offShortPortDecoratedEquiv hw e k x))}
    let E := offShortOriginalToDecoratedEquiv hw e d k B L J τ data
    let Y' := {y : Y // offShortTrueNonnested τ (E.symm y).val.1 (E.symm y).val.2}
    ∀ [Fintype Y'],
      2*(∑ z∈offShortActualOneOrientedCell N d k B L J G base τ e hSort,
        degreeGateNativeMarkedCoefficient N d G 1 b z) =
      ∑ p : Y', degreeGateNativeMarkedCoefficient N d G 1 b (e.val,(E.symm p.val).val,τ) := by
  intro T hw data Y E Y' I
  let A := offShortActualOneOrientedCell N d k B L J G base τ e hSort
  let A' := A∪A.map offNativeSwapMarks.toEmbedding
  let E₀ := offShortActualOrientationRawEquiv N d k B L J G base τ e hSort he
  let E₁ := offShortOriginalNonnestedPortEquiv hw e d k B L J τ data
  let F (z : {x // x∈A'}) : ℝ := degreeGateNativeMarkedCoefficient N d G 1 b z.val
  have hStart := off_short_original_actual_orientation_factor N d k B L J G base τ e hSort b
  have hSum := (E₁.symm.trans E₀).sum_comp F
  calc
    _ = ∑ z∈A',degreeGateNativeMarkedCoefficient N d G 1 b z := hStart.symm
    _ = ∑ z : {x // x∈A'},F z := by
      rw [Finset.univ_eq_attach,Finset.sum_attach]
    _ = _ := hSum.symm

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy