module

public import BookPrivateCavitySameMStaticTrueDegreeGateRepeatedWitness
public import BookPrivateCavitySameMStaticTrueDegreeGateAddress
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateAncestralBirths (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (e : Edge) (he : e∈s.graph) : List Offer :=
  if h : e=(0,1) then [] else
    let t := degreeGateBirthOf hs e he h
    let ht := degree_gate_birth_of_spec hs e he h
    let hParent := degree_gate_tree_parent_decreases s e t ht.1 ht.2
    degreeGateAncestralBirths s hs (degreeGateBirthParent t) hParent.1 ++ [t]
termination_by e.2
decreasing_by exact hParent.2

theorem degree_gate_ancestral_births_geom (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (e : Edge) (he : e∈s.graph) :
    let L := degreeGateAncestralBirths s hs e he
    L.toFinset⊆s.roster ∧ DegreeGateAncestral L.toFinset ∧ e∈degreeGatePositiveSupport L.toFinset := by
  generalize hK : e.2=k
  induction k using Nat.strong_induction_on generalizing e with
  | h k ih =>
    by_cases h : e=(0,1)
    · subst e
      simp [degreeGateAncestralBirths,DegreeGateAncestral,degreeGatePositiveSupport]
    · let t := degreeGateBirthOf hs e he h
      have ht := degree_gate_birth_of_spec hs e he h
      let p := degreeGateBirthParent t
      have hp := degree_gate_tree_parent_decreases s e t ht.1 ht.2
      have hpk : p.2<k := hp.2.trans_le hK.le
      obtain ⟨hSub,hA,hS⟩ := ih p.2 hpk p hp.1 rfl
      let Z := (degreeGateAncestralBirths s hs p hp.1).toFinset
      rw [degreeGateAncestralBirths,dif_neg h]
      change (degreeGateAncestralBirths s hs p hp.1 ++ [t]).toFinset⊆s.roster ∧ _
      have hZ : (degreeGateAncestralBirths s hs p hp.1 ++ [t]).toFinset=insert t Z := by
        ext q
        simp [Z,List.toFinset_append,or_comm]
      rw [hZ]
      have hMon : degreeGatePositiveSupport Z⊆degreeGatePositiveSupport (insert t Z) := fun q hq=>by
        rcases mem_insert.mp hq with rfl|hq
        · exact mem_insert_self _ _
        · obtain ⟨u,hu,hq⟩ := mem_biUnion.mp hq
          exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,mem_insert_of_mem hu,hq⟩)
      refine ⟨insert_subset_iff.mpr ⟨ht.1,hSub⟩,?_,?_⟩
      · intro u hu
        rcases mem_insert.mp hu with rfl|hu
        · exact hMon hS
        · exact hMon (hA _ hu)
      · apply mem_insert_of_mem
        refine mem_biUnion.mpr ⟨t,mem_insert_self _ _,?_⟩
        rcases ht.2 with heq|heq
        · exact mem_insert.mpr (Or.inl heq)
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr heq))

theorem degree_gate_union_positive_support (X Y : Finset Offer) :
    degreeGatePositiveSupport (X∪Y)=degreeGatePositiveSupport X∪degreeGatePositiveSupport Y := by
  unfold degreeGatePositiveSupport
  ext e
  simp only [mem_insert,mem_union,mem_biUnion]
  aesop

/-- Two actual marked candidate addresses have a canonical joint
positive ancestry. It is closed under parents and contains both
marked foci, regardless of repeated physical labels. -/
theorem degree_gate_two_mark_positive_ancestry (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (t u : Offer) (ht : t∈s.roster) (hu : u∈s.roster) :
    let Lt := degreeGateAncestralBirths s hs (degreeGateBirthParent t) (s.live t ht).1
    let Lu := degreeGateAncestralBirths s hs (degreeGateBirthParent u) (s.live u hu).1
    let X := Lt.toFinset∪Lu.toFinset
    X⊆s.roster ∧ DegreeGateAncestral X ∧
      degreeGateBirthParent t∈degreeGatePositiveSupport X ∧
      degreeGateBirthParent u∈degreeGatePositiveSupport X := by
  intro Lt Lu X
  obtain ⟨hLt,hAt,hFt⟩ := degree_gate_ancestral_births_geom s hs _ (s.live t ht).1
  obtain ⟨hLu,hAu,hFu⟩ := degree_gate_ancestral_births_geom s hs _ (s.live u hu).1
  have hX : degreeGatePositiveSupport X=degreeGatePositiveSupport Lt.toFinset∪degreeGatePositiveSupport Lu.toFinset :=
    degree_gate_union_positive_support _ _
  refine ⟨union_subset hLt hLu,?_,?_,?_⟩
  · intro q hq
    rw [hX]
    rcases mem_union.mp hq with h|h
    · exact mem_union_left _ (hAt q h)
    · exact mem_union_right _ (hAu q h)
  · rw [hX]; exact mem_union_left _ hFt
  · rw [hX]; exact mem_union_right _ hFu

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
