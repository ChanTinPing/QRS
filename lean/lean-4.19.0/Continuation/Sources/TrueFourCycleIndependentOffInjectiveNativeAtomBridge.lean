module

public import TrueFourCycleIndependentOffInjectiveOffAtom
public import TrueFourCycleIndependentOffRawAtomCleanPrice
public import TrueFourCycleIndependentOffRawOrderedLift
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem off_native_ancestry_top_le
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (e : Edge) (he : e∈S.graph) (t : Offer)
    (ht : t∈degreeGateAncestralBirths S hs e he) : t.c≤e.2 := by
  generalize hK : e.2=k
  induction k using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    rw [←hK]
    by_cases h : e=(0,1)
    · subst e
      simp [degreeGateAncestralBirths] at ht
    · let w := degreeGateBirthOf hs e he h
      have hw := degree_gate_birth_of_spec hs e he h
      let p := degreeGateBirthParent w
      have hp := degree_gate_tree_parent_decreases S e w hw.1 hw.2
      rw [degreeGateAncestralBirths,dite_eq_right h] at ht
      rcases List.mem_append.mp ht with ht'|ht'
      · exact (ih p.2 (hp.2.trans_le hK.le) p hp.1 ht' rfl).trans hp.2.le
      · have htEq : t=w := by simpa using ht'
        rw [htEq]
        exact (degree_gate_child_top w e hw.2).symm.le

/-- Original typed fork with zero paint deficit: both raw atom
exclusions follow. The atlas lifting premise is valid for the
canonical finite cover by its actual atlas equivalence. -/
theorem off_native_injective_chart_raw_atom
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (hTri : degreeGateTrianglesAreBirths S) (T : Finset Offer)
    (hTyped : degreeGateTyped S T) (d : ℕ)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster)
    (hne : t≠u) (hType : S.physical t=S.physical u) :
    let p := degreeGateBirthParent t
    let q := degreeGateBirthParent u
    let L := degreeGateAncestralBirths S hs p (S.live t ht).1
    let R := degreeGateAncestralBirths S hs q (S.live u hu).1
    let X := L.toFinset∪R.toFinset
    let e := degreeGateOrderedState (S.φ 0,S.φ 1)
    let A := degreeGateDirectRoster T d e none
    let m := degreeGateOfferAddress S hs t ht
    let n := degreeGateOfferAddress S hs u hu
    Set.InjOn S.φ ↑(degreeGateEdgeVertices (degreeGatePositiveSupport X)) →
    (∀ o∈A, ∃ (w : Offer) (hw : w∈S.roster), degreeGateOfferAddress S hs w hw=o) →
    offNativeNested S hs t u ht hu=false → m∈A → n∈A →
    OffNativeRawAtomClean T d (e,(m.1,n.1),m.2) := by
  intro p q L R X e A m n hInj hLift hFork hm hn
  obtain ⟨htR,huL⟩ := (off_native_fork_not_nested S hs t u ht hu).mp hFork
  have htL : t∉L := fun h=> (not_le_of_gt t.bc)
    (off_native_ancestry_top_le S hs p (S.live t ht).1 t h)
  have huR : u∉R := fun h=> (not_le_of_gt u.bc)
    (off_native_ancestry_top_le S hs q (S.live u hu).1 u h)
  have hAll := off_native_injective_positive_ancestor_clean S hs hTri t u ht hu hne hType
    hInj htL htR huL huR
  have hRaw : ∀ o∈degreeGatePositiveSelected A m n,o.2≠S.physical t := by
    intro o ho hType'
    rcases (Finset.mem_filter.mp ho).2 with h|h
    · obtain ⟨w,_,hw,_,hWL⟩ := off_fresh_positive_ancestor_has_synthetic_birth S hs p
        (S.live t ht).1 o h
      exact hAll w (Finset.mem_union_left _ (List.mem_toFinset.mpr hWL)) (hw.trans hType')
    · obtain ⟨w,_,hw,_,hWR⟩ := off_fresh_positive_ancestor_has_synthetic_birth S hs q
        (S.live u hu).1 o h
      exact hAll w (Finset.mem_union_right _ (List.mem_toFinset.mpr hWR)) (hw.trans hType')
  have hOff := off_native_injective_off_atom_clean S hs hTri T hTyped d t u ht hu hne hType hInj hLift
  have hnEq : n=(n.1,m.2) := Prod.ext rfl hType.symm
  have hNe : m≠n := fun h=>hne (degree_gate_offer_address_injective S hs _ _ _ _ h)
  have hClock := off_fresh_atom_clean_marks_incomparable T d e none m n
    (S.physical t) hm hn hNe rfl hType.symm hRaw
  unfold OffNativeRawAtomClean
  dsimp only
  change ¬DegreeGateClockCone m (n.1,m.2) ∧ ¬DegreeGateClockCone (n.1,m.2) m ∧ _ 
  rw [←hnEq]
  exact ⟨hClock.1,hClock.2,hRaw,hOff⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
