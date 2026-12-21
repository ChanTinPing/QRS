module

public import TrueFourCycleIndependentOffShortActualRelativeColumn
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- First literal debt with all original roots paid by actual
nonnegative pivot columns. This is the host integrand of the
guarded bound 7fd28bb8 on every a,b. -/
theorem off_short_actual_relative_all_roots
    (N d B L J : ℕ) (G : Graph) (base : Offer)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComplete : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hD : J<d) (dial h η : ℝ) (hh : 0<h)
    (hη : 0≤η) (hq : 0≤degreeGateModelQ h 1)
    (hCal : ∀ e : CutEdge G, ∀ τ∈liveProposals (physicalCompleteOffers N) G, ∀ k∈range (J+1),
      ∀ a∈range (L+1),∀ b∈range (L+1),
      let A := offShortActualOrderedLengthCell N d k B L J a b G base τ e hSort
      |(∑ z∈A,degreeGateNativeMarkedCoefficient N d G 1 dial z)-
        (∑ z∈A,offShortActualNativeLeadingWeight h k z)| ≤
        (A.card:ℝ)*(η*(degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1))) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
    (∑ e : CutEdge G, |offShortActualRootRelativeDebt N d B L J G base e hSort dial h|)≤
      ∑ a∈range (L+1),∑ b∈range (L+1),
        ∑ p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G,
          degreeGateModelQ h 1*η*(∑ k∈range (J+1),
            (h^k*degreeGateForkMass h a b (k+1) 1)*
            (∑ e : CutEdge G,((offShortTrueIncidenceMatrix G T hw h)^k) e
              (offShortActualLocalPivot N d a b G p))) := by
  intro T hw
  let P k a b e τ := offShortActualRelativeWordBankPrice N d k B L J a b G base τ e hSort
    hComplete hD h η
  let C (k a b : ℕ) := η*(degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1)
  let W (k a b : ℕ) (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G)
      (e : CutEdge G) :=
    ((offShortTrueIncidenceMatrix G T hw h)^k) e (offShortActualLocalPivot N d a b G p)
  calc
    _ ≤ ∑ e : CutEdge G,∑ τ∈T,∑ k∈range (J+1),∑ a∈range (L+1),∑ b∈range (L+1),P k a b e τ :=
      Finset.sum_le_sum (fun e _=>off_short_actual_root_relative_to_word_bank N d B L J G base e
        hSort hComplete hD dial h η hh (hCal e))
    _ = ∑ e : CutEdge G,∑ k∈range (J+1),∑ a∈range (L+1),∑ b∈range (L+1),∑ τ∈T,P k a b e τ := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ ≤ ∑ e : CutEdge G,∑ k∈range (J+1),∑ a∈range (L+1),∑ b∈range (L+1),
          ∑ p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G,C k a b*(h^k*W k a b p e) := by
      apply Finset.sum_le_sum
      intro e _
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro a _
      exact Finset.sum_le_sum (fun b _=>off_short_actual_relative_column_count N d k B L J a b
        G base e hSort hComplete hD h η hh hη hq)
    _ = _ := by
      -- Pull the two ordered arm indices out before commuting p,k,e:
      -- p depends on a,b and on neither of the other indices.
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset (CutEdge G))) (t:=range (L+1))]
      rw [Finset.sum_comm (s:=range (J+1)) (t:=range (L+1))]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm (s:=range (J+1)) (t:=range (L+1))]
      apply Finset.sum_congr rfl
      intro b _
      simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset (CutEdge G)))]
      rw [Finset.sum_comm (s:=range (J+1))]
      apply Finset.sum_congr rfl
      intro p _
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro e _
      unfold C W
      ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
