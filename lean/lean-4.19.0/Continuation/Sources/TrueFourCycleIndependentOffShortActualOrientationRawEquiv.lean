module

public import TrueFourCycleIndependentOffShortActualLiteralCellRead
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_short_literal_ordered_union_read
    (N d k B L J : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (z : DegreeGateHostMarkedObject)
    (hz : z∈(offShortActualOneOrientedCell N d k B L J G base τ e hSort)∪
      (offShortActualOneOrientedCell N d k B L J G base τ e hSort).map
        offNativeSwapMarks.toEmbedding) :
    z.1=e.val ∧ z.2.2=τ ∧
    offShortOriginalAdmitted (liveProposals (physicalCompleteOffers N) G) e.val d k τ z.2.1.1 z.2.1.2 ∧
    OffShortInjectiveNativeWindow B L J k z.2.1.1 z.2.1.2 ∧
    offShortTrueNonnested τ z.2.1.1 z.2.1.2 ∧
    (offShortActualFootprintTable N d k G base τ e hSort z.2.1.1 z.2.1.2).fullZero := by
  rcases Finset.mem_union.mp hz with h|h
  · obtain ⟨hr,ht,ha,hw,_,hn,hz⟩ :=
      off_short_literal_cell_read_native_conditions N d k B L J G base τ e hSort z h
    exact ⟨hr,ht,ha,hw,hn,hz⟩
  · obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨hr,ht,ha,hWin,hNe,hNN,hz⟩ :=
      off_short_literal_cell_read_native_conditions N d k B L J G base τ e hSort w hw
    exact ⟨hr,ht,(off_short_original_admission_swap _ _ _ _ _ _ _).mp ha,
      (off_short_native_window_swap _ _ _ _ _ _).mp hWin,⟨hNN.2,hNN.1⟩,
      (off_short_actual_table_zero_swap N d k G base τ e hSort _ _ he ha hNe).mp hz⟩

/-- This is the exact finite domain for the 3307d484 signed readout,
with the nonnested condition retained on both sides. -/
def offShortActualOrientationRawEquiv
    (N d k B L J : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G)) :
    let T := liveProposals (physicalCompleteOffers N) G
    let data := offShortActualFootprintTable N d k G base τ e hSort
    let X := offShortNativeRawFibre k (fun W V=>offShortOriginalAdmitted T e.val d k τ W V ∧
      OffShortInjectiveNativeWindow B L J k W V ∧ (data W V).fullZero)
    let A := offShortActualOneOrientedCell N d k B L J G base τ e hSort
    {x : X // offShortTrueNonnested τ x.val.1 x.val.2} ≃
      {z // z∈A∪A.map offNativeSwapMarks.toEmbedding} := by
  intro T data X A
  exact {
    toFun := fun x=>⟨(e.val,x.val.val,τ),off_short_ordered_admitted_is_literal_or_swap
      N d k B L J G base τ e hSort _ _ he x.val.property.2.1
      x.val.property.2.2.1
      (off_short_actual_zero_table_nondiagnonal N d k G base τ e hSort
        x.val.val.1 x.val.val.2 x.val.property.2.2.2)
      x.property x.val.property.2.2.2⟩
    invFun := fun z=>by
      have h := off_short_literal_ordered_union_read N d k B L J G base τ e hSort he z.val z.property
      have hA := h.2.2.1
      exact ⟨⟨z.val.2.1,(hA.2.2 k).mpr (by omega),hA,h.2.2.2.1,h.2.2.2.2.2⟩,h.2.2.2.2.1⟩
    left_inv := fun _=>Subtype.ext (Subtype.ext rfl)
    right_inv := fun z=>by
      apply Subtype.ext
      obtain ⟨hr,ht,_,_,_,_⟩ :=
        off_short_literal_ordered_union_read N d k B L J G base τ e hSort he z.val z.property
      exact Prod.ext hr.symm (Prod.ext rfl ht.symm)
  }

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy