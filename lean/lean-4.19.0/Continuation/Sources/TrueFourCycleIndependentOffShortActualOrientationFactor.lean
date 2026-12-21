module

public import TrueFourCycleIndependentOffShortActualRootRoster
public import TrueFourCycleIndependentOffShortRosterSaturation
public import TrueFourCycleIndependentOffTrueMarkOrientationDisjoint
public import TrueFourCycleIndependentOffNativeCoefficientSwap
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The literal mapped derivative list never contains the reversed
ordered entry, even before restricting to the retained window. -/
theorem off_short_physical_orientation_no_reverse
    (N d J : ℕ) (G : Graph) (e : Edge) (τ : Offer)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈degreeGatePhysicalShortMarkObjects N d J G e τ) :
    offNativeSwapMarks z∉degreeGatePhysicalShortMarkObjects N d J G e τ := by
  intro hSwap
  let L := (degreeGatePhysicalTauRoster N d G e τ).toList
  have hL : L.Nodup := Finset.nodup_toList _
  obtain ⟨x,hx,hxZ⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hz).1)
  obtain ⟨y,hy,hyZ⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hSwap).1)
  have hx' : x∈degreeGateTwoMarks L := hx
  have hy' : y∈degreeGateTwoMarks L := hy
  have hX := degree_gate_two_marks_roster L hL x.1 x.2.1 x.2.2 hx'
  have hY := degree_gate_two_marks_roster L hL y.1 y.2.1 y.2.2 hy'
  have hX₁ := (Finset.mem_filter.mp (Finset.mem_toList.mp hX.1)).2
  have hX₂ := (Finset.mem_filter.mp (Finset.mem_toList.mp hX.2.1)).2
  have hY₁ := (Finset.mem_filter.mp (Finset.mem_toList.mp hY.1)).2
  have hY₂ := (Finset.mem_filter.mp (Finset.mem_toList.mp hY.2.1)).2
  have hWords := hyZ.trans (congrArg offNativeSwapMarks hxZ).symm
  have hM : y.1=x.2.1 := Subtype.ext (Prod.ext
    (congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hWords)
    (hY₁.trans hX₂.symm))
  have hN : y.2.1=x.1 := Subtype.ext (Prod.ext
    (congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hWords)
    (hY₂.trans hX₁.symm))
  have hSwapY : y = (x.2.1,x.1,y.2.2) := Prod.ext hM (Prod.ext hN rfl)
  exact off_true_two_marks_not_reverse L hL x.1 x.2.1 x.2.2 y.2.2 hx' (hSwapY ▸ hy')

/-- Remove the factor two for the actual bounded retained cell by
putting back precisely its swapped orientation. -/
theorem off_short_original_actual_orientation_factor
    (N d k B L J : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) (dial : ℝ) :
    let A := offShortActualOneOrientedCell N d k B L J G base τ e hSort
    (∑ z∈A∪A.map offNativeSwapMarks.toEmbedding,
      degreeGateNativeMarkedCoefficient N d G 1 dial z) =
        2*(∑ z∈A,degreeGateNativeMarkedCoefficient N d G 1 dial z) := by
  intro A
  apply off_swap_union_weight
  · apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨w,hw,hEq⟩ := Finset.mem_map.mp hz'
    have hA := (Finset.mem_filter.mp hw).1
    have hB := (Finset.mem_filter.mp hz).1
    exact off_short_physical_orientation_no_reverse N d J G e.val τ w hA (hEq.symm ▸ hB)
  · intro z _
    exact off_native_marked_coefficient_swap N d G 1 dial z

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
