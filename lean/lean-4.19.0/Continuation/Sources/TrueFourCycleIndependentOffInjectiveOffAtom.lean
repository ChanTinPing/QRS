module

public import TrueFourCycleIndependentOffInjectivePositiveAtom
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem off_native_injective_off_atom_clean
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (hTri : degreeGateTrianglesAreBirths S) (T : Finset Offer)
    (hTyped : degreeGateTyped S T) (d : ℕ)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster)
    (hne : t≠u) (hSame : S.physical t=S.physical u) :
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
    ∀ o∈degreeGateMixedOff A e m n,o.2≠S.physical t := by
  intro p q L R X e A m n hInj hLift o ho hType
  obtain ⟨hoA,hoV,hm,hn⟩ := Finset.mem_filter.mp ho
  obtain ⟨w,hw,hW⟩ := hLift o hoA
  have hτ : S.physical w=S.physical t := (congrArg Prod.snd hW).trans hType
  have hpG := degree_gate_ancestral_births_geom S hs p (S.live t ht).1
  have hqG := degree_gate_ancestral_births_geom S hs q (S.live u hu).1
  have hX : X⊆S.roster := Finset.union_subset hpG.1 hqG.1
  have hpS : p∈degreeGatePositiveSupport X := by
    rw [degree_gate_union_positive_support]
    exact Finset.mem_union_left _ hpG.2.2
  have hqS : q∈degreeGatePositiveSupport X := by
    rw [degree_gate_union_positive_support]
    exact Finset.mem_union_right _ hqG.2.2
  have hLiftRow : ∃ r : Edge, ∃ hr : r∈S.graph,
      r∈degreeGatePositiveSupport X ∧ degreeGateResourceAddress S hs r hr=o.1 := by
    rcases hoV with h|h
    · obtain ⟨r,hr,hR,hAddr,_⟩ :=
        off_native_actual_visited_positive_edge S hs T hTyped p (S.live t ht).1 o.1 h
      exact ⟨r,hr,by rw [degree_gate_union_positive_support]; exact Finset.mem_union_left _ hR,hAddr⟩
    · obtain ⟨r,hr,hR,hAddr,_⟩ :=
        off_native_actual_visited_positive_edge S hs T hTyped q (S.live u hu).1 o.1 h
      exact ⟨r,hr,by rw [degree_gate_union_positive_support]; exact Finset.mem_union_right _ hR,hAddr⟩
  obtain ⟨r,hr,hrS,hAddr⟩ := hLiftRow
  have hrW : r=degreeGateBirthParent w := by
    apply degree_gate_resource_address_injective S hs r _ hr (S.live w hw).1
    exact hAddr.trans (congrArg Prod.fst hW).symm
  subst r
  have hpT : p∈t.edges := by simp [p,degreeGateBirthParent,Offer.edges]
  have hqT : q∈u.edges := by simp [q,degreeGateBirthParent,Offer.edges]
  have hwT : degreeGateBirthParent w∈w.edges := by simp [degreeGateBirthParent,Offer.edges]
  have hCases := degree_gate_injective_marks_unique_on_support S hs hTri X hX hInj
    t u (S.physical t) ht hu hne rfl hSame.symm p q hpT hqT hpS hqS
    w hw hτ (degreeGateBirthParent w) hwT hrS
  rcases hCases with rfl|rfl
  · exact hm (Or.inl hW.symm)
  · exact hn (Or.inl hW.symm)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
