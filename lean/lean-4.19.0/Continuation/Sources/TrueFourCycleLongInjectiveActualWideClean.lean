module

public import TrueFourCycleLongInjectiveActualRetainedFilter
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Clean geometry remains exact at large native depth: no short
word-length or residual-depth condition is needed for this transport.
The large cutoff only makes the old finite physical mark roster
total, not closer to an independent host. -/
theorem longInjective_actual_wide_root_clean
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (z : DegreeGateHostMarkedObject)
    (hz : z∈longInjectiveActualOrientedRootSet N d B L J G base e hS) :
    z.1=e.val ∧ z.2.2∈liveProposals (physicalCompleteOffers N) G ∧
    z∈degreeGatePhysicalShortMarkObjects N d J G e.val z.2.2 ∧
    OffNativeRawAtomClean (liveProposals (physicalCompleteOffers N) G) d z ∧
    DegreeGateSharedIndex z.2.1.1 z.2.1.2 0 := by
  obtain ⟨τ,hτ,hz⟩ := mem_biUnion.mp hz
  obtain ⟨k,_,hZ⟩ := mem_biUnion.mp hz
  have hKeys := longInjective_actual_oriented_root_type N d B L J k G base τ e hS he hZ
  obtain ⟨hKL,hKR,_⟩ := (hKeys.2.2 k).mpr (by omega)
  let a := z.2.1.1.length-(k+1)
  let b := z.2.1.2.length-(k+1)
  have hL : z.2.1.1.length=k+1+a := by unfold a; omega
  have hR : z.2.1.2.length=k+1+b := by unfold b; omega
  have hO : z∈offShortActualOrderedLengthCell N d k B L J a b G base τ e hS :=
    mem_filter.mpr ⟨mem_union_left _ hZ,hL,hR⟩
  obtain ⟨hz',hZero,hNN⟩ := off_short_actual_ordered_relative_atoms N d k B L J a b G
    base τ e hS he z hO
  let T := liveProposals (physicalCompleteOffers N) G
  let M := offNativeSelectedMarkLift N d (k+1+a) (k+1+b) (k+1) G base z hz'
  let S := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  have hFork : offNativeNested S hs M.t M.u M.ht M.hu=false := by
    apply off_short_raw_nonnested_implies_typed
    rw [M.addrLeft,M.addrRight]
    exact hNN
  have hClean := off_native_canonical_injective_raw_atom N d (k+1+a) (k+1+b) (k+1)
    G base z hz' hZero hFork
  exact ⟨hKeys.1,hKeys.2.1.symm ▸ hτ,hKeys.2.1.symm ▸ (mem_filter.mp hZ).1,
    hClean,(hKeys.2.2 0).mpr (by omega)⟩

/-- The actual charged middle carrier is exactly the original
selected wide-root slice with the literal middle time condition.
The extra clean and shared tests in the charging theorem do not
remove anything from this wide injective sector. -/
theorem longInjective_actual_middle_selected_exact
    (N d q B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset) :
    longInjectiveMiddleSelectedAt N d q J G e.val
      (longInjectiveActualComplementSelected N d B L J G base)=
    (longInjectiveActualOrientedLongRootSet N d B L (2*d) G base e hS).filter
      (DegreeGateMiddleMark N d q J G) := by
  classical
  let R := longInjectiveActualOrientedLongRootSet N d B L (2*d) G base e hS
  have he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G) :=
    mem_filter.mpr ⟨hComp e.property,List.mem_toFinset.mp e.property⟩
  ext w
  constructor
  · intro hw
    obtain ⟨hM,hSelect,hClean,hPos⟩ := mem_filter.mp hw
    obtain ⟨τ,hτ,hObj⟩ := mem_biUnion.mp hM
    have hKey := (degree_gate_middle_object_keys N d q J G e.val τ w hObj).1
    have hIn : w∈(longInjectiveActualSelectedRootRoster N d B L (2*d) G base).filter
        (fun w=>w.1=e.val) := mem_filter.mpr ⟨hSelect.1,hKey⟩
    rw [longInjective_actual_selected_root_filter N d B L (2*d) G base e hComp hS] at hIn
    exact mem_filter.mpr ⟨hIn,(mem_filter.mp hObj).2⟩
  · intro hw
    obtain ⟨hR,hM⟩ := mem_filter.mp hw
    have hw' : w∈longInjectiveActualOrientedRootSet N d B (2*d) (2*d) G base e hS :=
      (mem_sdiff.mp hR).1
    obtain ⟨hRoot,ht,hObj,hClean,hPos⟩ := longInjective_actual_wide_root_clean N d B (2*d)
      (2*d) G base e hS he w hw'
    have hIn : w∈(longInjectiveActualSelectedRootRoster N d B L (2*d) G base).filter
        (fun w=>w.1=e.val) := by
      rw [longInjective_actual_selected_root_filter N d B L (2*d) G base e hComp hS]
      exact hR
    have hObj' : w∈degreeGatePhysicalMiddleMarkObjects N d q J G e.val w.2.2 :=
      mem_filter.mpr ⟨(mem_filter.mp hObj).1,hM⟩
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨w.2.2,ht,hObj'⟩,
      ⟨(mem_filter.mp hIn).1,hM.1⟩,hClean,hPos⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
