module

public import TrueFourCycleIndependentOffShortActualFootprintTable
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_short_admitted_words_in_literal_sector
    (N d k : ℕ) (G : Graph) (e : Edge) (τ : Offer) (W V : DegreeGateWord)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (hA : offShortOriginalAdmitted (liveProposals (physicalCompleteOffers N) G) e d k τ W V)
    (hne : W≠V) :
    (e,(W,V),τ) ∈ degreeGateNativeMarkedSector N d W.length V.length (k+1) G := by
  apply Finset.mem_biUnion.mpr
  refine ⟨e,he,Finset.mem_image.mpr ⟨((W,τ),(V,τ)),?_,rfl⟩⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨?_,?_⟩, (fun h=>hne (congrArg Prod.fst h)),rfl,rfl,rfl,hA.2.2⟩
  · exact (degree_gate_direct_roster_spec _ _ _ _ _ _).mpr hA.1
  · exact (degree_gate_direct_roster_spec _ _ _ _ _ _).mpr hA.2.1

/-- Exact weighted interface using an actual footprint table, with no
supplied decoder or footprint geometry. The raw coefficient can be
inserted for F before taking the absolute value at each root. -/
theorem off_short_original_actual_weighted_ports
    (N d k B L J : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ a∈T,Eligible G a := fun _ h=>(mem_filter.mp h).2
    let data := offShortActualFootprintTable N d k G base τ e hSort
    let X := offShortNativeRawFibre k (fun W V=>offShortOriginalAdmitted T e.val d k τ W V ∧
      OffShortInjectiveNativeWindow B L J k W V ∧ (data W V).fullZero)
    let Y := {x : OffShortPortDecorated hw e k // offShortPortWindowZero e d k B L J τ data
      (offShortIndexedForget e k (offShortPortDecoratedEquiv hw e k x))}
    ∀ [Fintype X] [Fintype Y], ∀ F : X → ℝ,
      (∑ x : X,F x) = ∑ y : Y,F ((offShortOriginalToDecoratedEquiv hw e d k B L J τ data).symm y) := by
  intro T hw data X Y I₁ I₂ F
  exact (offShortOriginalToDecoratedEquiv hw e d k B L J τ data).symm.sum_comp F |>.symm

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
