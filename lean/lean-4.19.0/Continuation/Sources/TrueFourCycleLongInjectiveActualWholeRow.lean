module

public import TrueFourCycleLongInjectiveActualOrientationPartition
public import TrueFourCycleLongInjectiveActualShapeRoster
public import TrueFourCycleIndependentOffShortActualWholeRowSigmaReadout
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Literal row bridge: retain exact triangular depth and lower trunk
cutoffs. The mark is the readout's closing type, so summing types is
exactly the weight of the disjoint physical shape union. -/
theorem longInjective_actual_whole_row_exact
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (hL : L≤J) (dial : ℝ) :
    let f := degreeGateNativeMarkedCoefficient N d G 1 dial
    2*(offShortActualOneOrientedRow N d B J J G base e hS dial-
       offShortActualOneOrientedRow N d B L J G base e hS dial) =
    ∑ k∈range (J+1),∑ a∈range (J+1),∑ b∈range (J+1),
      if B≤k ∧ (L<a∨L<b) ∧ k+1+a+b≤J then
        ∑ z∈longInjectiveActualAllTypeShape N d k B L J a b G base e hS,f z
      else 0 := by
  classical
  intro f
  let T := liveProposals (physicalCompleteOffers N) G
  let I := range (J+1)
  let A (k a b : ℕ) (τ : Offer) := longInjectiveOrderedCell N d k B L J a b G base τ e hS
  let F (k a b : ℕ) (τ : Offer) := ∑ z∈A k a b τ,f z
  let w (l k : ℕ) (τ : Offer) :=
    ∑ z∈offShortActualOneOrientedCell N d k B l J G base τ e hS,f z
  have hRow : 2*(offShortActualOneOrientedRow N d B J J G base e hS dial-
        offShortActualOneOrientedRow N d B L J G base e hS dial) =
      ∑ τ∈T,∑ k∈I,∑ a∈I,∑ b∈I,F k a b τ := by
    change 2*((∑ τ∈T,∑ k∈I,w J k τ)-(∑ τ∈T,∑ k∈I,w L k τ))=_
    rw [←sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro τ _
    rw [←sum_sub_distrib,mul_sum]
    exact sum_congr rfl (fun k _=>longInjective_actual_orientation_rectangle_complement
      N d k B L J G base τ e hS he hL dial)
  have hSwap : (∑ τ∈T,∑ k∈I,∑ a∈I,∑ b∈I,F k a b τ)=
      ∑ k∈I,∑ a∈I,∑ b∈I,∑ τ∈T,F k a b τ := by
    calc
      _ = ∑ k∈I,∑ τ∈T,∑ a∈I,∑ b∈I,F k a b τ := sum_comm
      _ = ∑ k∈I,∑ a∈I,∑ τ∈T,∑ b∈I,F k a b τ :=
        sum_congr rfl (fun _ _=>sum_comm)
      _ = _ := sum_congr rfl (fun _ _=>sum_congr rfl (fun _ _=>sum_comm))
  rw [hRow,hSwap]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  have hDis : (T : Set Offer).PairwiseDisjoint (A k a b) := by
    intro τ _ σ _ hne
    change Disjoint (A k a b τ) (A k a b σ)
    exact disjoint_left.mpr (fun z hz hw=>hne
      ((longInjective_actual_shape_type_read N d k B L J a b G base τ e hS he z hz).symm.trans
        (longInjective_actual_shape_type_read N d k B L J a b G base σ e hS he z hw)))
  by_cases h : B≤k ∧ (L<a∨L<b) ∧ k+1+a+b≤J
  · rw [ite_eq_left h]
    exact (Finset.sum_biUnion hDis).symm
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro τ _
    apply sum_eq_zero
    intro z hz
    exfalso
    by_cases hl : L<a∨L<b
    · change z∈longInjectiveOrderedCell N d k B L J a b G base τ e hS at hz
      rw [longInjectiveOrderedCell,ite_eq_left hl] at hz
      obtain ⟨hU,hA,hB⟩ := mem_filter.mp hz
      obtain ⟨_,_,_,hWin,_,_⟩ :=
        off_short_literal_ordered_union_read N d k B J J G base τ e hS he z hU
      have hCut := hWin.2.2.2
      exact h ⟨hWin.1,hl,by omega⟩
    · simp [A,longInjectiveOrderedCell,hl] at hz

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
