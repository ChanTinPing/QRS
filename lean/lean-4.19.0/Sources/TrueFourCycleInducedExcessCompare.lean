module

public import BookJointSurvivalRetainedScaffold
@[expose] public section

/-! Induced geometric excess is monotone under arbitrary enlargement
inside a realized two-parent birth log, not merely along prefixes in
one exposure order. This makes it possible to compare shapes revealed
in a forward and a backward order. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section

theorem enrolled_outside_card {m : ℕ} (L : BirthLog m) (U : Finset ℕ)
    (hInit : L.initial⊆U) :
    ((Finset.univ : Finset (Fin m)).filter (fun j => L.label j∉U)).card =
    (L.enrolled \ U).card := by
  classical
  let S := (Finset.univ : Finset (Fin m)).filter (fun j => L.label j∉U)
  have hEq : S.image L.label=L.enrolled \ U := by
    ext x
    rw [Finset.mem_image,Finset.mem_sdiff]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩),
        (Finset.mem_filter.mp hj).2⟩
    · rintro ⟨hE,hU⟩
      rcases Finset.mem_union.mp hE with hi | hJ
      · exact (hU (hInit hi)).elim
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hJ
        exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hU⟩,rfl⟩
  rw [←hEq,Finset.card_image_of_injective _ L.labelInj]

theorem induced_two_parent_excess_monotone {m : ℕ} (L : BirthLog m) (U : Finset ℕ)
    (hInit : L.initial⊆U) (hU : U⊆L.enrolled) :
    (within U L.host).card+2*L.enrolled.card ≤
      (within L.enrolled L.host).card+2*U.card := by
  classical
  let S := (Finset.univ : Finset (Fin m)).filter (fun j => L.label j∉U)
  let R := L.selectedBirthResources S
  have hDis : Disjoint (within U L.host) R := by
    apply Finset.disjoint_left.mpr
    intro e he hR
    obtain ⟨⟨j,b⟩,hj,rfl⟩ := Finset.mem_image.mp hR
    have hL : L.label j∉U := (Finset.mem_filter.mp (Finset.mem_product.mp hj).1).2
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp he
    apply hL
    change (edge (L.label j) (L.parent j b)).1∈U at h₁
    change (edge (L.label j) (L.parent j b)).2∈U at h₂
    rcases le_total (L.label j) (L.parent j b) with h | h
    · rwa [edge_of_le h] at h₁
    · rwa [edge_comm,edge_of_le h] at h₂
  have hSmall : within U L.host⊆within L.enrolled L.host :=
    fun _ he => let h := Finset.mem_filter.mp he
      Finset.mem_filter.mpr ⟨h.1,hU h.2.1,hU h.2.2⟩
  have hBig : R⊆within L.enrolled L.host := (L.selectedBirthResources_ordinary S).trans L.ordinaryWithin
  have hCard := Finset.card_le_card (Finset.union_subset hSmall hBig)
  rw [Finset.card_union_of_disjoint hDis,L.selectedBirthResources_card,
    enrolled_outside_card L U hInit,Finset.card_sdiff_of_subset hU] at hCard
  have hLe := Finset.card_le_card hU
  omega

theorem birth_induced_excess_exact {m : ℕ} (L : BirthLog m) :
    (within L.enrolled L.host).card=L.seed.card+2*m+L.extra.card := by
  have hR := L.scaffold_exact_card (Finset.univ : Finset (Fin m))
    (Finset.Subset.refl L.extra)
  rw [Finset.card_univ,Fintype.card_fin] at hR
  have hEq : L.scaffold (Finset.univ : Finset (Fin m)) L.extra=within L.enrolled L.host := by
    rw [←L.enrolled_partition]
    rfl
  rw [hEq] at hR
  omega

theorem enrolled_birth_labels_exact {m : ℕ} (L : BirthLog m) :
    L.enrolled.card=L.initial.card+m := by
  classical
  have hDis : Disjoint L.initial (Finset.univ.image L.label) := by
    apply Finset.disjoint_left.mpr
    intro e hI hJ
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hJ
    exact (L.freshRank j).ne' (L.initRank _ hI)
  unfold BirthLog.enrolled
  rw [Finset.card_union_of_disjoint hDis,Finset.card_image_of_injective _ L.labelInj,
    Finset.card_univ,Fintype.card_fin]

/-- Two independently ordered certificates on the same physical host
can be compared by their sets of enrolled labels, with only the
explicit constant offset for their different seeds. -/
theorem birth_log_excess_compare
    {m n : ℕ} (A : BirthLog m) (B : BirthLog n)
    (hHost : A.host=B.host)
    (hStart : B.initial⊆A.enrolled) (hLabels : A.enrolled⊆B.enrolled) :
    A.extra.card + A.seed.card + 2*B.initial.card ≤
      B.extra.card + B.seed.card + 2*A.initial.card := by
  have h := induced_two_parent_excess_monotone B A.enrolled hStart hLabels
  rw [←hHost,birth_induced_excess_exact A,hHost,birth_induced_excess_exact B,
    enrolled_birth_labels_exact A,enrolled_birth_labels_exact B] at h
  omega

end
end JSP960.TrueFourCycle
