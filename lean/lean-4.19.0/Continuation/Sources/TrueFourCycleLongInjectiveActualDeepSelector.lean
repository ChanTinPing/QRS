module

public import TrueFourCycleLongInjectiveActualWideClean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The original ordered two-mark list remains nodup after erasing
its private remainder witnesses, so changing list to Finset in the
deep branch does not alter any multiplicity. -/
theorem longInjective_actual_deep_selector_sum
    (N d q B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset) (b : ℝ) :
    (∑ τ∈liveProposals (physicalCompleteOffers N) G,
      longInjectivePhysicalSelectedDeep N d q G e.val τ
        (longInjectiveActualComplementSelected N d B L J G base) b) =
    2*∑ z∈(longInjectiveActualOrientedLongRootSet N d B L (2*d) G base e hS).filter
        (fun z=>J<degreeGateNativePositiveCount N d G z ∧ DegreeGateDeepMark d q z),
        degreeGateNativeMarkedCoefficient N d G 1 b z := by
  classical
  let T := liveProposals (physicalCompleteOffers N) G
  let R := longInjectiveActualOrientedLongRootSet N d B L (2*d) G base e hS
  let W (τ : Offer) :=
    (degreeGatePhysicalRootMarks N d G e.val τ).map
      (fun z=>((e.val,(z.1.1.1,z.2.1.1.1),τ):DegreeGateHostMarkedObject))
  let F := degreeGateNativeMarkedCoefficient N d G 1 b
  let D (z : DegreeGateHostMarkedObject) := J<degreeGateNativePositiveCount N d G z ∧ DegreeGateDeepMark d q z
  let A (τ : Offer) := (W τ).toFinset.filter (fun z=>DegreeGateDeepMark d q z ∧
    longInjectiveActualComplementSelected N d B L J G base z)
  have he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G) :=
    mem_filter.mpr ⟨hComp e.property,List.mem_toFinset.mp e.property⟩
  have root_info (z : DegreeGateHostMarkedObject) (hz : z∈R) :
      z.2.2∈T ∧ z∈(W z.2.2).toFinset := by
    have hz' : z∈longInjectiveActualOrientedRootSet N d B (2*d) (2*d) G base e hS :=
      (mem_sdiff.mp hz).1
    obtain ⟨_,hτ,hMarks,_,_⟩ := longInjective_actual_wide_root_clean N d B (2*d)
      (2*d) G base e hS he z hz'
    exact ⟨hτ,(mem_filter.mp hMarks).1⟩
  have hKey (τ : Offer) (z : DegreeGateHostMarkedObject) (hz : z∈(W τ).toFinset) :
      z.1=e.val ∧ z.2.2=τ := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact ⟨rfl,rfl⟩
  have hCell (τ : Offer) :
      longInjectivePhysicalSelectedDeep N d q G e.val τ
        (longInjectiveActualComplementSelected N d B L J G base) b=2*∑ z∈A τ,F z := by
    have hn : (W τ).Nodup := degree_gate_physical_mark_objects_nodup N d G e.val τ
    unfold A
    rw [Finset.sum_filter,List.sum_toFinset _ hn]
    simp only [W,longInjectivePhysicalSelectedDeep,List.map_map,Function.comp_def,
      Bool.and_eq_true,decide_eq_true_eq,F]
  have hDis : (T : Set Offer).PairwiseDisjoint A := by
    intro τ _ σ _ hne
    change Disjoint (A τ) (A σ)
    apply disjoint_left.mpr
    intro z hτ hσ
    exact hne ((hKey τ z (mem_filter.mp hτ).1).2.symm.trans
      (hKey σ z (mem_filter.mp hσ).1).2)
  have hUnion : T.biUnion A=R.filter D := by
    ext z
    constructor
    · intro hz
      obtain ⟨τ,_,hτ⟩ := mem_biUnion.mp hz
      obtain ⟨hW,hDeep,hSel⟩ := mem_filter.mp hτ
      have hIn : z∈(longInjectiveActualSelectedRootRoster N d B L (2*d) G base).filter
          (fun z=>z.1=e.val) := mem_filter.mpr ⟨hSel.1,(hKey τ z hW).1⟩
      rw [longInjective_actual_selected_root_filter N d B L (2*d) G base e hComp hS] at hIn
      exact mem_filter.mpr ⟨hIn,hSel.2,hDeep⟩
    · intro hz
      obtain ⟨hR,hD⟩ := mem_filter.mp hz
      obtain ⟨hτ,hW⟩ := root_info z hR
      have H : z∈(longInjectiveActualSelectedRootRoster N d B L (2*d) G base).filter
          (fun z=>z.1=e.val) := by
        rw [longInjective_actual_selected_root_filter N d B L (2*d) G base e hComp hS]
        exact hR
      exact mem_biUnion.mpr ⟨z.2.2,hτ,mem_filter.mpr ⟨hW,hD.2,
        ⟨(mem_filter.mp H).1,hD.1⟩⟩⟩
  change (∑ τ∈T,_) = 2*∑ z∈R.filter D,F z
  simp_rw [hCell]
  rw [←Finset.mul_sum,←Finset.sum_biUnion hDis,hUnion]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
