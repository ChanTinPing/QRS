module

public import BookJointSurvivalPaidCount
@[expose] public section

/-! Banning every selected retained clock type costs only linearly
many incidences per physical resource, even when the full chains
are long. This is uniform over counterfactual private searches. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

theorem ResourceForest.retained_child_count {A : Type*} (T : ResourceForest A)
    (marks : Finset A) (x : A) :
    (children (T.retain marks) T.parent x).card ≤
      1+(roots (T.chainForest marks).nodes (T.chainForest marks).parent).card := by
  classical
  by_cases hR : x ∈ T.retain marks
  · by_cases hC : x ∈ T.cutpoints marks
    · have hs : children (T.retain marks) T.parent x ⊆
          roots (T.chainForest marks).nodes (T.chainForest marks).parent := by
        intro e he
        have hh : e ∈ T.retain marks ∧ T.parent e = some x := by
          simp only [children,Finset.mem_filter] at he
          exact he
        have hNode : e ∈ (T.chainForest marks).nodes :=
          (T.mem_chainNodes_iff marks e).mpr ⟨hh.1,by simp [hh.2]⟩
        have hRoot : (T.chainForest marks).parent e = none := by
          change T.chainUp marks e = none
          cases hp : T.chainUp marks e with
          | none => exact rfl
          | some p =>
            obtain ⟨hP,hOff⟩ := (T.chainUp_iff marks e p).mp hp
            have hEq : x = p := Option.some.inj (hh.2.symm.trans hP)
            exact (hOff (hEq ▸ hC)).elim
        simp only [roots,Finset.mem_filter]
        exact ⟨hNode,hRoot⟩
      exact (Finset.card_le_card hs).trans (by omega)
    · rw [(T.root_or_branch_cutpoint hR hC).2]
      omega
  · have hE : children (T.retain marks) T.parent x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have hh : e ∈ T.retain marks ∧ T.parent e = some x := by
        simp only [children,Finset.mem_filter] at he
        exact he
      exact hR (T.retain_closed marks e hh.1 x hh.2)
    rw [hE,Finset.card_empty]
    omega

noncomputable def BirthLog.retainedBirthTypes {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (birthType : Fin m → Offer) : Finset Offer := by
  classical
  exact (L.retainedBirths marks).image birthType

/-- The per-resource loss is bounded by the number of retained children
of that resource plus at most its own birth type. -/
theorem BirthLog.retained_birth_incidence_le {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (birthType : Fin m → Offer) (hType : ∀ i, faceVerts (birthType i) = L.birthVertices i)
    (e : Edge) :
    (incidence (L.retainedBirthTypes marks birthType) e).card ≤
      1+(children (L.asResourceForest.retain marks) L.resourceParent e).card := by
  classical
  let B := L.retainedBirths marks
  let Pivot := B.filter (fun i => edge (L.parent i false) (L.parent i true) = e)
  let Young := B.filter (fun i => ∃ b, e = L.bornEdge i b)
  have hSupport : incidence (L.retainedBirthTypes marks birthType) e ⊆
      (Pivot ∪ Young).image birthType := by
    intro T hT
    obtain ⟨hI,hF⟩ := Finset.mem_filter.mp hT
    obtain ⟨i,hi,hv⟩ := Finset.mem_image.mp hI
    rw [← hv,L.birthFace_edges i (hType i)] at hF
    simp only [Finset.mem_insert,Finset.mem_singleton] at hF
    refine Finset.mem_image.mpr ⟨i,?_,hv⟩
    rcases hF with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,false,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,true,h⟩)
  have hYoung : Young.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨b,hb⟩ := (Finset.mem_filter.mp hj).2
    have he : (i,a) = (j,b) := L.birth_code_injective (ha.symm.trans hb)
    exact congrArg Prod.fst he
  have hSpoke (i : Fin m) (hi : i ∈ Pivot) :
      ∃ b, L.bornEdge i b ∈ L.asResourceForest.retain marks :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  let port (i : Fin m) := if h : i ∈ Pivot then L.bornEdge i (Classical.choose (hSpoke i h)) else (0,0)
  have hPivot : Pivot.card ≤ (children (L.asResourceForest.retain marks) L.resourceParent e).card := by
    apply Finset.card_le_card_of_injOn port
    · intro i hi
      change i ∈ Pivot at hi
      simp only [port,dite_eq_left hi,Finset.mem_coe,children,Finset.mem_filter]



      exact ⟨Classical.choose_spec (hSpoke i hi),
        (L.resourceParent_birth i _).trans (congrArg some (Finset.mem_filter.mp hi).2)⟩
    · intro i hi j hj hij
      change i ∈ Pivot at hi
      change j ∈ Pivot at hj
      simp only [port,dite_eq_left hi,dite_eq_left hj] at hij
      have he : (i,Classical.choose (hSpoke i hi)) = (j,Classical.choose (hSpoke j hj)) :=
        L.birth_code_injective hij
      exact congrArg Prod.fst he
  have hUp := (Finset.card_le_card hSupport).trans Finset.card_image_le
  exact hUp.trans ((Finset.card_union_le _ _).trans (by omega))

theorem BirthLog.repair_banned_incidence_le {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    (birthType : Fin m → Offer) (hType : ∀ i, faceVerts (birthType i) = L.birthVertices i)
    (a : ℕ) (hSparse : ∀ U, (within U L.seed).card ≤ a*U.card) (e : Edge) :
    (incidence (L.retainedBirthTypes (L.repairMarks offers) birthType) e).card ≤
      2+(4*a+24)*L.extra.card := by
  have h1 := L.retained_birth_incidence_le (L.repairMarks offers) birthType hType e
  have h2 := L.asResourceForest.retained_child_count (L.repairMarks offers) e
  have h3 := L.actual_repair_chain_count offers a hSparse
  change (children (L.asResourceForest.retain (L.repairMarks offers)) L.resourceParent e).card ≤ _ at h2
  omega

end JSP960.BookJointSurvival
