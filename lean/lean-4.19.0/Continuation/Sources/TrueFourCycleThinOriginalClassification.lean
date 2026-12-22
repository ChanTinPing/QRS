module

public import TrueFourCycleThinJointDebitAssembly
public import TrueFourCycleIndependentOffActualRosterEndpoint
public import BookPrivateCavitySameMStaticTrueDegreeGateAncestryAtlas
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

private theorem physical_clock_ancestor_iff
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    {t u : Offer} (ht : t∈S.roster) (hu : u∈S.roster) :
    t∈degreeGateAncestralBirths S hs (degreeGateBirthParent u) (S.live u hu).1 ↔
      DegreeGateStrictCone (degreeGateOfferAddress S hs t ht) (degreeGateOfferAddress S hs u hu).1 := by
  let A := degreeGateAncestralBirths S hs (degreeGateBirthParent u) (S.live u hu).1
  have hA : A.toFinset⊆S.roster :=
    (degree_gate_ancestral_births_geom S hs (degreeGateBirthParent u) (S.live u hu).1).1
  have hc : degreeGateCandidateCode S hs t=degreeGateOfferAddress S hs t ht := by
    rw [degreeGateCandidateCode,dite_eq_left ht]
  change t∈A ↔ _
  rw [←hc,show (degreeGateOfferAddress S hs u hu).1=
    degreeGateResourceAddress S hs (degreeGateBirthParent u) (S.live u hu).1 from rfl]
  refine Iff.trans ?_ (degree_gate_ancestral_code_atlas S hs (degreeGateBirthParent u)
    (S.live u hu).1 (degreeGateCandidateCode S hs t))
  constructor
  · intro h
    exact mem_image_of_mem _ (List.mem_toFinset.mpr h)
  · intro h
    obtain ⟨s,hsA,he⟩ := mem_image.mp h
    have hst := degree_gate_candidate_code_inj S hs (hA hsA) ht he
    exact hst ▸ List.mem_toFinset.mp hsA

/-- The typed clock-cone test and the literal raw-word test mark the
same nested occurrences. Distinct codes do not collide at the
non-strict endpoint of either clock cone. -/
theorem off_thin_selected_lift_nonnested_iff
    {T : Finset Offer} {d : ℕ} {base : Offer} {z : DegreeGateHostMarkedObject}
    (J : OffNativeOrderedMarkLift T d base z) :
    let S := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
    let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
    offNativeNested S hs J.t J.u J.ht J.hu=false ↔
      offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2 := by
  intro S hs
  have hNe : (z.2.1.1,z.2.2)≠(z.2.1.2,z.2.2) := by
    intro h
    apply J.distinct
    exact degree_gate_offer_address_injective S hs J.t J.u J.ht J.hu
      (J.addrLeft.trans (h.trans J.addrRight.symm))
  have hLeft := physical_clock_ancestor_iff S hs J.ht J.hu
  have hRight := physical_clock_ancestor_iff S hs J.hu J.ht
  rw [J.addrLeft,J.addrRight] at hLeft
  rw [J.addrLeft,J.addrRight] at hRight
  rw [off_native_fork_not_nested]
  unfold offShortTrueNonnested DegreeGateClockCone
  simp only [hLeft,hRight,hNe,Ne.symm hNe,false_or]

/-- The short selector uses the ordered arm rectangle. Its cutoff is
computed on each original pair, so the complementary sector gets
exactly its own arm lengths. -/
def offThinRectangleCutoff (L : ℕ) (z : DegreeGateHostMarkedObject) : ℕ :=
  let k := longInjectiveCommonCount z
  let a := z.2.1.1.length-k
  let b := z.2.1.2.length-k
  if a≤L ∧ b≤L then a+b+1 else 0

def offThinOriginalMarkTag (N d L : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject) : OffSecondSector :=
  let k := longInjectiveCommonCount z
  if H : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length k G then
    offNativeSelectedMarkedSector N d z.2.1.1.length z.2.1.2.length k
      (offThinRectangleCutoff L z) G base ⟨z,H⟩
  else .nested

theorem off_thin_original_mark_tag_no_impossible
    (N d L : ℕ) (G : Graph) (base : Offer) (e : Edge) (t : Offer)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (z : DegreeGateHostMarkedObject) (hz : z∈longInjectiveOriginalRootMarkBank N d G e t) :
    offThinOriginalMarkTag N d L G base z≠.injectiveDisjoint := by
  have h := longInjective_original_root_mark_native_sector N d G e t he z hz
  unfold offThinOriginalMarkTag
  dsimp only
  rw [dite_eq_left h]
  exact off_native_original_lift_no_injective_disjoint _ _ _ _

theorem off_thin_original_mark_tag_nested_iff
    (N d L : ℕ) (G : Graph) (base : Offer) (e : Edge) (t : Offer)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (z : DegreeGateHostMarkedObject) (hz : z∈longInjectiveOriginalRootMarkBank N d G e t) :
    offThinOriginalMarkTag N d L G base z=.nested ↔
      ¬offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2 := by
  let T := liveProposals (physicalCompleteOffers N) G
  let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  have h := longInjective_original_root_mark_native_sector N d G e t he z hz
  let J := offNativeSelectedMarkLift N d z.2.1.1.length z.2.1.2.length (longInjectiveCommonCount z)
    G base z h
  have hNest := off_thin_selected_lift_nonnested_iff J
  change offNativeNested C hs J.t J.u J.ht J.hu=false ↔ _ at hNest
  unfold offThinOriginalMarkTag
  dsimp only
  rw [dite_eq_left h]
  change J.sector J.third (longInjectiveCommonCount z) (offThinRectangleCutoff L z)=.nested ↔ _
  rw [←hNest]
  unfold OffNativeOrderedMarkLift.sector offOriginalMarkedSector offNativeExposureSector offSecondSector
  cases offNativeNested C hs J.t J.u J.ht J.hu
  · simp only [Bool.false_eq_true,ite_false]
    split_ifs <;> simp_all
  · simp

/-- The empty formal-disjoint injective cell carries no coefficient in
the complete native derivative on a reachable host. -/
theorem off_thin_native_classified_sector_partition
    (N d L : ℕ) (G : Graph) (base : Offer)
    (hG : G.Sublist (physicalCompleteGraph N)) :
    longInjectiveFiniteOrdinaryMean N d G (offShortReleaseActualGradient N base G)=
      ∑ s∈(Finset.univ.erase OffSecondSector.injectiveDisjoint),
        offThinNativeSignedSector N d G base (offThinOriginalMarkTag N d L G base) s := by
  let tag := offThinOriginalMarkTag N d L G base
  have hZero : offThinNativeSignedSector N d G base tag .injectiveDisjoint=0 := by
    unfold offThinNativeSignedSector
    rw [div_eq_mul_inv]
    apply mul_eq_zero_of_left
    apply Finset.sum_eq_zero
    intro e he
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro τ _
    trans ∫ _b in (0:ℝ)..1,(0:ℝ)
    · apply intervalIntegral.integral_congr
      intro b _
      apply mul_eq_zero_of_right
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro z hz
      let : DecidablePred (fun z=>tag z=.injectiveDisjoint) := fun _ => Classical.propDecidable _
      have H := Finset.mem_filter.mp hz
      exact (off_thin_original_mark_tag_no_impossible N d L G base e τ
        (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hG.subset (List.mem_toFinset.mp he)),
          List.mem_toFinset.mp he⟩) z H.1 H.2).elim
    · simp
  calc
    _ = ∑ s : OffSecondSector,offThinNativeSignedSector N d G base tag s :=
      off_thin_native_sector_partition N d G base tag
    _ = _ := by
      rw [←Finset.sum_erase_add _ _ (Finset.mem_univ OffSecondSector.injectiveDisjoint),hZero,add_zero]

#print axioms off_thin_selected_lift_nonnested_iff
#print axioms off_thin_original_mark_tag_nested_iff
#print axioms off_thin_native_classified_sector_partition
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
