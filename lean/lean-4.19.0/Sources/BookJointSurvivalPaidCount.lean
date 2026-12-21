module

public import BookJointSurvivalCanonicalAssay
@[expose] public section

/-! Every retained birth contributes one genuine preceding pair factor
except at a charged cutpoint or retained twin. The loss is linear in
the number of extra resources, not in the logical assay depth. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

noncomputable def BirthLog.retainedBirths {m : ℕ} (L : BirthLog m)
    (marks : Finset Edge) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => ∃ b, L.bornEdge i b ∈ L.asResourceForest.retain marks)

noncomputable def BirthLog.cutBirths {m : ℕ} (L : BirthLog m)
    (marks : Finset Edge) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => ∃ b, L.bornEdge i b ∈ L.asResourceForest.cutpoints marks)

noncomputable def BirthLog.eligiblePairedBirths {m : ℕ} (L : BirthLog m)
    (marks : Finset Edge) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun j => j ∉ L.retainedTwins marks ∧
    ∃ (i : Fin m) (b d : Bool),
      (L.asResourceForest.chainForest marks).step (L.bornEdge j d) (L.bornEdge i b))

theorem BirthLog.cutBirths_card {m : ℕ} (L : BirthLog m) (marks : Finset Edge) :
    (L.cutBirths marks).card ≤ (L.asResourceForest.cutpoints marks).card := by
  classical
  have hB (i : Fin m) (hi : i ∈ L.cutBirths marks) :
      ∃ b, L.bornEdge i b ∈ L.asResourceForest.cutpoints marks :=
    (Finset.mem_filter.mp hi).2
  let image (i : Fin m) := if h : i ∈ L.cutBirths marks
    then L.bornEdge i (Classical.choose (hB i h)) else (0,0)
  refine Finset.card_le_card_of_injOn image ?_ ?_
  · intro i hi
    change i ∈ L.cutBirths marks at hi
    simp only [image,dite_eq_left hi]
    exact Classical.choose_spec (hB i hi)
  · intro i hi j hj hij
    change i ∈ L.cutBirths marks at hi
    change j ∈ L.cutBirths marks at hj
    simp only [image,dite_eq_left hi,dite_eq_left hj] at hij
    have hPair : (i,Classical.choose (hB i hi)) = (j,Classical.choose (hB j hj)) :=
      L.birth_code_injective hij
    exact congrArg Prod.fst hPair

theorem BirthLog.has_birthCode_if_parent {m : ℕ} (L : BirthLog m) {e p : Edge}
    (h : L.resourceParent e = some p) : ∃ i b, e = L.bornEdge i b := by
  classical
  by_cases hCode : ∃ q : Fin m×Bool, edge (L.label q.1) (L.parent q.1 q.2) = e
  · obtain ⟨⟨i,b⟩,hi⟩ := hCode
    exact ⟨i,b,hi.symm⟩
  · simp [BirthLog.resourceParent,hCode] at h

theorem BirthLog.noncut_nontwin_retained_eligible {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    {j : Fin m}
    (hR : j ∈ L.retainedBirths marks) (hNotCut : j ∉ L.cutBirths marks)
    (hNotTwin : j ∉ L.retainedTwins marks) : j ∈ L.eligiblePairedBirths marks := by
  classical
  obtain ⟨d,hd⟩ := (Finset.mem_filter.mp hR).2
  let T := L.asResourceForest
  let f := L.bornEdge j d
  have hFCut : f ∉ T.cutpoints marks := fun h => hNotCut (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d,h⟩)
  have hC := T.root_or_branch_cutpoint hd hFCut
  have hP : 0 < (children (T.retain marks) T.parent f).card := by rw [hC.2]; omega
  obtain ⟨e,he⟩ := Finset.card_pos.mp hP
  have heF : e ∈ T.retain marks ∧ T.parent e = some f := by
    simp only [children,Finset.mem_filter] at he
    exact he
  have hfF : f ∈ T.chainNodes marks := (T.mem_chainNodes_iff marks f).mpr ⟨hd,hC.1⟩
  have heNodes : e ∈ T.chainNodes marks :=
    (T.mem_chainNodes_iff marks e).mpr ⟨heF.1,by simp [heF.2]⟩
  have hCut : T.chainUp marks e = some f := (T.chainUp_iff marks e f).mpr ⟨heF.2,hFCut⟩
  have hStep : (T.chainForest marks).step f e := ⟨hfF,heNodes,hCut⟩
  obtain ⟨i,b,he⟩ := L.has_birthCode_if_parent heF.2
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,hNotTwin,i,b,d,he ▸ hStep⟩

theorem BirthLog.eligible_paid_count {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    (a : ℕ) (hSparse : ∀ U, (within U L.seed).card ≤ a*U.card) :
    let M := L.repairMarks offers
    (L.retainedBirths M).card - (8*a+48)*L.extra.card ≤ (L.eligiblePairedBirths M).card := by
  classical
  intro M
  have hCover : L.retainedBirths M ⊆ L.eligiblePairedBirths M ∪ (L.cutBirths M ∪ L.retainedTwins M) := by
    intro i hi
    by_cases hC : i ∈ L.cutBirths M
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hC)
    by_cases hT : i ∈ L.retainedTwins M
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hT)
    · exact Finset.mem_union_left _ (L.noncut_nontwin_retained_eligible M hi hC hT)
  have hD := (Finset.card_le_card hCover).trans (Finset.card_union_le ..)
  have hB := Finset.card_union_le (L.cutBirths M) (L.retainedTwins M)
  have hC := (L.cutBirths_card M).trans (L.repair_cutpoints_card offers a hSparse)
  have hE := (L.twins_paid_by_chains M).trans (L.actual_repair_chain_count offers a hSparse)
  have hSum : (4*a+24)*L.extra.card + (4*a+24)*L.extra.card = (8*a+48)*L.extra.card := by ring
  omega

end JSP960.BookJointSurvival
