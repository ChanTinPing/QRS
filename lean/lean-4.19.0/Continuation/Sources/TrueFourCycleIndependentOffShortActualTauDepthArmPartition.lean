module

public import TrueFourCycleIndependentOffShortNativeToCleanWordBank
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Literal one-orientation coefficient doubled, then split by the
two *ordered* actual arm lengths.  Each entry appears once. -/
theorem off_short_actual_tau_depth_arm_partition
    (N d k B L J : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (dial : ℝ) :
    2*(∑ z∈offShortActualOneOrientedCell N d k B L J G base τ e hSort,
      degreeGateNativeMarkedCoefficient N d G 1 dial z) =
    ∑ a∈range (L+1),∑ b∈range (L+1),
      ∑ z∈offShortActualOrderedLengthCell N d k B L J a b G base τ e hSort,
        degreeGateNativeMarkedCoefficient N d G 1 dial z := by
  let A := offShortActualOneOrientedCell N d k B L J G base τ e hSort
  let S := A∪A.map offNativeSwapMarks.toEmbedding
  let F := fun z=>degreeGateNativeMarkedCoefficient N d G 1 dial z
  rw [←off_short_original_actual_orientation_factor N d k B L J G base τ e hSort dial]
  change (∑ z∈S,F z)=∑ a∈range (L+1),∑ b∈range (L+1),
    ∑ z∈S.filter (fun z=>z.2.1.1.length=k+1+a ∧ z.2.1.2.length=k+1+b),F z
  simp only [Finset.sum_filter]
  have move :
      (∑ a∈range (L+1),∑ b∈range (L+1),∑ z∈S,
        if z.2.1.1.length=k+1+a ∧ z.2.1.2.length=k+1+b then F z else 0) =
      ∑ z∈S,∑ a∈range (L+1),∑ b∈range (L+1),
        if z.2.1.1.length=k+1+a ∧ z.2.1.2.length=k+1+b then F z else 0 := by
    calc
      _ = ∑ a∈range (L+1),∑ z∈S,∑ b∈range (L+1),_ := by
        exact Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [move]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨_,_,hA,hWin,_,_⟩ :=
    off_short_literal_ordered_union_read N d k B L J G base τ e hSort he z hz
  obtain ⟨hW,hV,_⟩ := (hA.2.2 k).mpr (by omega)
  let a := z.2.1.1.length-(k+1)
  let b := z.2.1.2.length-(k+1)
  have hza : z.2.1.1.length=k+1+a := by dsimp [a]; omega
  have hzb : z.2.1.2.length=k+1+b := by dsimp [b]; omega
  have ha : a∈range (L+1) := by
    have h := hWin.2.1
    apply Finset.mem_range.mpr
    omega
  have hb : b∈range (L+1) := by
    have h := hWin.2.2.1
    apply Finset.mem_range.mpr
    omega
  symm
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp only [hza,hzb,true_and,ite_true]
    · intro j _ hj
      have hh : z.2.1.2.length≠k+1+j := fun hh=>hj (by omega)
      simp [hh]
    · exact fun h=>(h hb).elim
  · intro j _ hj
    have hh : z.2.1.1.length≠k+1+j := fun hh=>hj (by omega)
    simp [hh]
  · exact fun h=>(h ha).elim

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
