module

public import TrueFourCycleIndependentOffShortActualRowOperands
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offShortActualRootRoster
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) : Finset DegreeGateHostMarkedObject :=
  (liveProposals (physicalCompleteOffers N) G).biUnion (fun τ=>
    (range (J+1)).biUnion (fun k=>offShortActualOneOrientedCell N d k B L J G base τ e hSort))

theorem off_short_native_one_cell_keys
    (N d k B L J : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) {z : DegreeGateHostMarkedObject}
    (hz : z∈offShortActualOneOrientedCell N d k B L J G base τ e hSort) :
    z.1=e.val ∧ z.2.2=τ ∧
      ∀ j,DegreeGateSharedIndex z.2.1.1 z.2.1.2 j↔j<k+1 := by
  obtain ⟨hMem,hA,_,_,_,_⟩ := Finset.mem_filter.mp hz
  exact ⟨(degree_gate_mark_object_keys N d J G e.val τ z hMem).1,
    (degree_gate_mark_object_keys N d J G e.val τ z hMem).2,hA.2.2⟩

/-- No duplicate identified gate or depth in the native original
row. In particular the signed total is exactly the finite sum over
the original τ,k blocks; no triangle-wise absolute value appears. -/
theorem off_short_actual_root_roster_sum
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) (dial : ℝ) :
    (∑ z∈offShortActualRootRoster N d B L J G base e hSort,
      degreeGateNativeMarkedCoefficient N d G 1 dial z) =
      offShortActualOneOrientedRow N d B L J G base e hSort dial := by
  unfold offShortActualRootRoster offShortActualOneOrientedRow
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_biUnion
    intro k _ l _ hNe
    apply Finset.disjoint_left.mpr
    intro z hk hl
    have hK := (off_short_native_one_cell_keys N d k B L J G base τ e hSort hk).2.2
    have hL := (off_short_native_one_cell_keys N d l B L J G base τ e hSort hl).2.2
    rcases lt_or_gt_of_ne hNe with h|h
    · have hLt := (hK k).mp ((hL k).mpr (by omega))
      have hind := (hK (k+1)).mp ((hL (k+1)).mpr (by omega))
      omega
    · have hind := (hL (l+1)).mp ((hK (l+1)).mpr (by omega))
      omega
  · intro τ _ σ _ hNe
    apply Finset.disjoint_left.mpr
    intro z hτ hσ
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hτ
    obtain ⟨l,_,hl⟩ := Finset.mem_biUnion.mp hσ
    exact hNe ((off_short_native_one_cell_keys N d k B L J G base τ e hSort hk).2.1.symm.trans
      (off_short_native_one_cell_keys N d l B L J G base σ e hSort hl).2.1)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
