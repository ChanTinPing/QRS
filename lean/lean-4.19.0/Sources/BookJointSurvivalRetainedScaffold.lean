module

public import BookJointSurvivalTrimReset
@[expose] public section

/-! The host charge of the retained physical skeleton is exactly two
new resources per retained birth, plus the actual seed and selected
extra edges, irrespective of repeated marks or shared root vertices. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

def BirthLog.selectedBirthResources {m : ℕ} (L : BirthLog m) (selected : Finset (Fin m)) :
    Finset Edge :=
  (selected ×ˢ (Finset.univ : Finset Bool)).image (fun p => L.bornEdge p.1 p.2)

theorem BirthLog.selectedBirthResources_card {m : ℕ} (L : BirthLog m) (selected : Finset (Fin m)) :
    (L.selectedBirthResources selected).card = 2*selected.card := by
  unfold BirthLog.selectedBirthResources
  have hInj : Function.Injective (fun p : Fin m × Bool => L.bornEdge p.1 p.2) := L.birth_code_injective
  rw [Finset.card_image_of_injective _ hInj,Finset.card_product]
  simp [mul_comm]

theorem BirthLog.selectedBirthResources_ordinary {m : ℕ} (L : BirthLog m)
    (selected : Finset (Fin m)) : L.selectedBirthResources selected ⊆ L.ordinary := by
  intro e he
  obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp he
  exact L.bornEdge_ordinary i b

theorem BirthLog.selectedBirthResources_disjoint_seed {m : ℕ} (L : BirthLog m)
    (selected : Finset (Fin m)) : Disjoint L.seed (L.selectedBirthResources selected) := by
  apply Finset.disjoint_left.mpr
  intro e hs he
  obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp he
  exact L.bornEdge_not_seed i b hs

def BirthLog.scaffold {m : ℕ} (L : BirthLog m)
    (selected : Finset (Fin m)) (extras : Finset Edge) : Finset Edge :=
  L.seed ∪ L.selectedBirthResources selected ∪ extras

theorem BirthLog.scaffold_exact_card {m : ℕ} (L : BirthLog m)
    (selected : Finset (Fin m)) {extras : Finset Edge} (hExtra : extras ⊆ L.extra) :
    (L.scaffold selected extras).card = L.seed.card + extras.card + 2*selected.card := by
  have hS : L.seed ∪ L.selectedBirthResources selected ⊆ L.ordinary :=
    Finset.union_subset Finset.subset_union_left (L.selectedBirthResources_ordinary selected)
  have hDis : Disjoint (L.seed ∪ L.selectedBirthResources selected) extras :=
    L.asEnrollment.disjoint.mono hS hExtra
  unfold BirthLog.scaffold
  rw [Finset.card_union_of_disjoint hDis,
    Finset.card_union_of_disjoint (L.selectedBirthResources_disjoint_seed selected),
    L.selectedBirthResources_card]
  omega

theorem BirthLog.scaffold_in_host {m : ℕ} (L : BirthLog m)
    (selected : Finset (Fin m)) {extras : Finset Edge} (hExtra : extras ⊆ L.extra) :
    L.scaffold selected extras ⊆ L.host := by
  have hS : L.seed ∪ L.selectedBirthResources selected ⊆ L.ordinary :=
    Finset.union_subset Finset.subset_union_left (L.selectedBirthResources_ordinary selected)
  have h : L.scaffold selected extras ⊆ L.ordinary ∪ L.extra :=
    Finset.union_subset_union hS hExtra
  rw [L.enrolled_partition] at h
  exact h.trans (Finset.filter_subset _ _)

/-- Every retained birth's actual pivot is a seed, a retained birth
resource, or an enrolled extra. This records exactly the physical
parent references available to the skeleton shape decoder. -/
theorem BirthLog.retained_pivot_in_scaffold {m : ℕ} (L : BirthLog m)
    (marks : Finset Edge) {i : Fin m} (hi : i ∈ L.retainedBirths marks) :
    edge (L.parent i false) (L.parent i true) ∈ L.scaffold (L.retainedBirths marks) L.extra := by
  classical
  let p := edge (L.parent i false) (L.parent i true)
  obtain ⟨b,hb⟩ := (Finset.mem_filter.mp hi).2
  have hpR := L.asResourceForest.retain_closed marks _ hb p (L.resourceParent_birth i b)
  have hpH := (Finset.mem_filter.mp hpR).1
  change p ∈ within L.enrolled L.host at hpH
  rw [← L.enrolled_partition] at hpH
  rcases Finset.mem_union.mp hpH with hO | hX
  · rcases Finset.mem_union.mp hO with hS | hBirth
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hS)
    · obtain ⟨⟨j,c⟩,_,hCode⟩ := Finset.mem_image.mp hBirth
      have hEq : L.bornEdge j c = p := hCode
      have hj : j ∈ L.retainedBirths marks :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,hEq.symm ▸ hpR⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(j,c),Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩,hEq⟩))
  · exact Finset.mem_union_right _ hX

end JSP960.BookJointSurvival
