module

public import TrueFourCycleIndependentOffShortActualWholeLeadingSigmaReadout
public import TrueFourCycleIndependentOffShortNativeToCleanWordBank
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

private def offShortBankConstant {α β : Type*} (_E : α ≃ β) [Fintype β] (z : ℝ) : ℝ :=
  ∑ _x : β,z

/-- One ordered cell's payment after readout in the literal compatible
word bank. The first mark and its swap were already split by a,b, so
no factor of two is introduced here. -/
def offShortActualRelativeWordBankPrice
    (N d k B L J a b : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComplete : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hD : J<d) (h η : ℝ) : ℝ :=
  if ok : B≤k ∧ k+1+a+b≤J ∧ a≤L ∧ b≤L then
    let E := offShortActualNativeToCleanWordBank N d k B L J a b G base τ e hSort
      hComplete ok.1 ok.2.1 hD ok.2.2.1 ok.2.2.2
    letI := Fintype.ofEquiv _ E
    offShortBankConstant E (η*(degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1))
  else 0

/-- Pull the true per-ordered-cell calibration through the exact
native-to-physical dependent equivalence, at the literal first debt. -/
theorem off_short_actual_root_relative_to_word_bank
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComplete : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hD : J<d) (dial h η : ℝ) (hh : 0<h)
    (hCal : ∀ τ∈liveProposals (physicalCompleteOffers N) G, ∀ k∈range (J+1),
      ∀ a∈range (L+1),∀ b∈range (L+1),
      let A := offShortActualOrderedLengthCell N d k B L J a b G base τ e hSort
      |(∑ z∈A,degreeGateNativeMarkedCoefficient N d G 1 dial z)-
        (∑ z∈A,offShortActualNativeLeadingWeight h k z)| ≤
        (A.card:ℝ)*(η*(degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1))) :
    |offShortActualRootRelativeDebt N d B L J G base e hSort dial h|≤
    ∑ τ∈liveProposals (physicalCompleteOffers N) G,∑ k∈range (J+1),
      ∑ a∈range (L+1),∑ b∈range (L+1),
        offShortActualRelativeWordBankPrice N d k B L J a b G base τ e hSort hComplete hD h η := by
  let T := liveProposals (physicalCompleteOffers N) G
  have he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G) :=
    Finset.mem_filter.mpr ⟨hComplete e.property,List.mem_toFinset.mp e.property⟩
  let A k a b τ := offShortActualOrderedLengthCell N d k B L J a b G base τ e hSort
  let X k a b τ := ∑ z∈A k a b τ,degreeGateNativeMarkedCoefficient N d G 1 dial z
  let Y k a b τ := ∑ z∈A k a b τ,offShortActualNativeLeadingWeight h k z
  have hx : 2*offShortActualOneOrientedRow N d B L J G base e hSort dial =
      ∑ τ∈T,∑ k∈range (J+1),∑ a∈range (L+1),∑ b∈range (L+1),X k a b τ := by
    unfold offShortActualOneOrientedRow
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact off_short_actual_tau_depth_arm_partition N d k B L J G base τ e hSort he dial
  have hy : offShortActualCompatibleLeadingRow N d B L J G base e hSort h =
      ∑ τ∈T,∑ k∈range (J+1),∑ a∈range (L+1),∑ b∈range (L+1),Y k a b τ := by
    unfold offShortActualCompatibleLeadingRow
    change 2*(∑ τ∈T,∑ k∈range (J+1),∑ z∈offShortActualOneOrientedCell N d k B L J G base τ e hSort,
      offShortActualNativeLeadingWeight h k z)=_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact off_short_actual_tau_depth_arm_leading_partition N d k B L J G base τ e hSort he h hh
  rw [offShortActualRootRelativeDebt,hx,hy]
  simp only [←Finset.sum_sub_distrib]
  have hCell (τ) (hτ : τ∈T) (k) (hk : k∈range (J+1))
      (a) (ha : a∈range (L+1)) (b) (hb : b∈range (L+1)) :
      |X k a b τ-Y k a b τ| ≤
        offShortActualRelativeWordBankPrice N d k B L J a b G base τ e hSort hComplete hD h η := by
    by_cases ok : B≤k ∧ k+1+a+b≤J ∧ a≤L ∧ b≤L
    · refine (hCal τ hτ k hk a ha b hb).trans_eq ?_
      rw [offShortActualRelativeWordBankPrice,dif_pos ok]
      simp only [offShortBankConstant,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      congr 1
      symm
      let E := offShortActualNativeToCleanWordBank N d k B L J a b G base τ e hSort
        hComplete ok.1 ok.2.1 hD ok.2.2.1 ok.2.2.2
      letI := Fintype.ofEquiv _ E
      exact_mod_cast (Fintype.card_congr (offShortActualNativeToCleanWordBank N d k B L J a b G
        base τ e hSort hComplete ok.1 ok.2.1 hD ok.2.2.1 ok.2.2.2)).symm.trans
          (Fintype.card_coe (A k a b τ))
    · have hEmpty : A k a b τ = ∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro z hz
        obtain ⟨hU,hA,hB⟩ := Finset.mem_filter.mp hz
        obtain ⟨_,_,_,hWin,_,_⟩ :=
          off_short_literal_ordered_union_read N d k B L J G base τ e hSort he z hU
        exact ok ⟨hWin.1,by have := hWin.2.2.2; omega,
          by have := Finset.mem_range.mp ha; omega, by have := Finset.mem_range.mp hb; omega⟩
      simp [X,Y,hEmpty,offShortActualRelativeWordBankPrice,ok]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ hτ=>?_ )
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk=>?_ )
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha=>?_ )
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb=>hCell τ hτ k hk a ha b hb)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
