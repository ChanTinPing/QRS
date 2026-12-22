module

public import TrueFourCycleLongInjectiveCellPrice
public import TrueFourCycleIndependentOffShortActualWholeLeadingSigmaReadout
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Exact reindex of the wide ordered retained cell; this preserves the
actual physical seed type and both admitted ordered marks. The long
seam count later sums seed types before counting paths. -/
def longInjectiveActualCompatibleSigmaEquiv
    (N d k B L J a b : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComplete : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hB : B≤k) (hCut : k+1+a+b≤J) (hD : J<d) (hout : L<a ∨ L<b) :
    OffShortNativeCompatibleSigma N d a b k G τ e ≃
      longInjectiveOrderedCell N d k B L J a b G base τ e hSort := by
  simpa only [longInjectiveOrderedCell,ite_eq_left hout] using
    offShortActualCompatibleSigmaEquiv N d k B J J a b G base τ e hSort
      hComplete hB hCut hD (by omega) (by omega)

theorem longInjective_actual_leading_sigma_readout
    (N d k B L J a b : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComplete : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hB : B≤k) (hCut : k+1+a+b≤J) (hD : J<d) (hout : L<a ∨ L<b)
    (h : ℝ) :
    (∑ z∈longInjectiveOrderedCell N d k B L J a b G base τ e hSort,
      offShortActualNativeLeadingWeight h k z) =
      offShortActualLeadingSigmaCellSum N d k B J J a b G base τ e hSort hComplete hD h := by
  rw [offShortActualLeadingSigmaCellSum,dite_eq_left ⟨hB,hCut,by omega,by omega⟩]
  rw [longInjectiveOrderedCell,ite_eq_left hout]
  let E := offShortActualCompatibleSigmaEquiv N d k B J J a b G base τ e hSort hComplete
    hB hCut hD (by omega) (by omega)
  let : Fintype (OffShortNativeCompatibleSigma N d a b k G τ e) := Fintype.ofEquiv _ E.symm
  let F (z : offShortActualOrderedLengthCell N d k B J J a b G base τ e hSort) :=
    offShortActualNativeLeadingWeight h k z.val
  have hSum := E.sum_comp F
  rw [Finset.univ_eq_attach,Finset.sum_attach] at hSum
  exact hSum.symm

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
