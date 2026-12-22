module

public import TrueFourCycleIndependentOffShortActualLeadingArmPartition
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offShortActualLeadingSigmaCellSum
    (N d k B L J a b : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComplete : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hD : J<d) (h : ℝ) : ℝ :=
  if hOk : B≤k ∧ k+1+a+b≤J ∧ a≤L ∧ b≤L then
    let E := offShortActualCompatibleSigmaEquiv N d k B L J a b G base τ e hSort
      hComplete hOk.1 hOk.2.1 hD hOk.2.2.1 hOk.2.2.2
    letI := Fintype.ofEquiv _ E.symm
    ∑ x : OffShortNativeCompatibleSigma N d a b k G τ e,
      offShortActualNativeLeadingWeight h k (offShortNativeCompatibleGraft N d a b k G τ e x)
  else 0

theorem off_short_actual_whole_leading_row_sigma_readout
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComplete : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hD : J<d) (h : ℝ) (hh : 0<h) :
    offShortActualCompatibleLeadingRow N d B L J G base e hSort h =
    ∑ τ∈liveProposals (physicalCompleteOffers N) G,∑ k∈range (J+1),
      ∑ a∈range (L+1),∑ b∈range (L+1),
        offShortActualLeadingSigmaCellSum N d k B L J a b G base τ e hSort hComplete hD h := by
  have he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G) :=
    Finset.mem_filter.mpr ⟨hComplete e.property,List.mem_toFinset.mp e.property⟩
  unfold offShortActualCompatibleLeadingRow
  change 2*(∑ τ∈liveProposals (physicalCompleteOffers N) G, ∑ k∈range (J+1),
    ∑ z∈offShortActualOneOrientedCell N d k B L J G base τ e hSort,
      offShortActualNativeLeadingWeight h k z)=_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [off_short_actual_tau_depth_arm_leading_partition N d k B L J G base τ e hSort he h hh]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hOk : B≤k ∧ k+1+a+b≤J ∧ a≤L ∧ b≤L
  · rw [offShortActualLeadingSigmaCellSum,dite_eq_left hOk]
    let E := offShortActualCompatibleSigmaEquiv N d k B L J a b G base τ e hSort hComplete
      hOk.1 hOk.2.1 hD hOk.2.2.1 hOk.2.2.2
    let : Fintype (OffShortNativeCompatibleSigma N d a b k G τ e) := Fintype.ofEquiv _ E.symm
    let F (z : offShortActualOrderedLengthCell N d k B L J a b G base τ e hSort) :=
      offShortActualNativeLeadingWeight h k z.val
    have hSum := E.sum_comp F
    rw [Finset.univ_eq_attach,Finset.sum_attach] at hSum
    exact hSum.symm
  · rw [offShortActualLeadingSigmaCellSum,dite_eq_right hOk]
    apply Finset.sum_eq_zero
    intro z hz
    exfalso
    obtain ⟨hU,hA,hB⟩ := Finset.mem_filter.mp hz
    obtain ⟨_,_,_,hWin,_,_⟩ :=
      off_short_literal_ordered_union_read N d k B L J G base τ e hSort he z hU
    have hCut := hWin.2.2.2
    exact hOk ⟨hWin.1,by omega,by have := Finset.mem_range.mp ha; omega,
      by have := Finset.mem_range.mp hb; omega⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy