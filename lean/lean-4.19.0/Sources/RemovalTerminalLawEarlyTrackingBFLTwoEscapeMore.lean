module

public import RemovalTerminalLawEarlyTrackingBFLTwoEscapeBalance
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants

def BFLDenseBatch₂ (z : ℕ) (C : Finset ℕ) (E : Finset Edge) : Prop :=
  ∃ F : Finset ℕ, F.Nonempty ∧ Disjoint C F ∧ (∀ v∈F,2≤v ∧ v<z) ∧
    (selectedInside C E).card+2*F.card+1≤(selectedInside (C∪F) E).card

theorem bfl_twoescape_more (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (ht : ladderRun emptyLadder w=some t)
    (hB : BFLBoundedWord M w) (hc : escapeCount w=2)
    (C : Finset ℕ) (hz : t.last∈C)
    (a b : ℕ) (ha : 2≤a) (hab : a<b) (hbz : b<t.last) (hac : a∉C) (hb : b∈C)
    (hpre : ∀ j<a,j∈C) (hgap : ∀ j,a<j → j<b → j∉C)
    (V : Finset Edge)
    (hV : ∀ ed∈V,ed∈t.edges ∧ ed.1∈Finset.Ico a b ∧ ed.2∈C ∧ ed.2=b)
    (hneed : (b∈bflDefectRows w ∧ 1≤V.card) ∨ 2≤V.card)
    (hpar : b+1∈C → bflOldPred w (b+1)∈Finset.Ico a b) :
    BFLDenseBatch₂ t.last C t.edges := by
  classical
  let F₁ := Finset.Ico a b
  have hF₁ : ∀ v∈F₁,2≤v ∧ v<t.last := by
    intro v hv
    have hh := Finset.mem_Ico.mp hv
    omega
  have hD₁ : Disjoint C F₁ := bfl_single_gap_disjoint C a b hac hgap
  have hnF₁ : F₁.Nonempty := ⟨a,Finset.mem_Ico.mpr ⟨le_rfl,hab⟩⟩
  have notV (q p : ℕ) (hp : p≠b) : (q,p)∉V := fun h => hp (hV _ h).2.2.2
  have finish (F : Finset ℕ) (q : Edge) (hqb : q.2≠b)
      (hD : Disjoint C F) (hF : ∀ v∈F,2≤v ∧ v<t.last)
      (hprior : ∀ v∈F,∀ x<v,x∈C∪F) (hsub : F₁⊆F)
      (hq : q∈t.edges ∧ q.1∈F ∧ q.2∈C) :
      (selectedInside C t.edges).card+2*F.card+1≤(selectedInside (C∪F) t.edges).card := by
    have H := bfl_actual_defect_gain M hM w t ht hB C F (insert q V) hD hF hprior (by
      intro ed hed
      rcases Finset.mem_insert.mp hed with rfl|hv
      · exact hq
      · exact ⟨(hV _ hv).1,hsub (hV _ hv).2.1,(hV _ hv).2.2.1⟩)
    obtain ⟨x,p⟩ := q
    rw [Finset.card_insert_of_notMem (notV x p hqb)] at H
    rcases hneed with ⟨heq,hm⟩|hm
    · have hf := bflTwoEscape_defects_of_selected w hc C F hD b hb heq
      omega
    · have hf := bflTwoEscape_defects_all w hc F
      omega
  by_cases hs : b+1∈C
  · have hPar := hpar hs
    have hne : b+1∉bflDefectRows w := by
      intro hh
      have HO := (bfl_marked_incoming M hM w t ht hB (b+1) (by omega) (by omega)).2.1.mpr
        ((bflDefectRows_mem w (b+1)).mp hh).2
      have HP : bflOldPred w (b+1)=0 := by simp [bflOldPred,HO]
      have H := Finset.mem_Ico.mp hPar
      omega
    have hOld := bfl_nondefect_pred M hM w t ht hB (b+1) (by omega) (by omega) hne
    have hEq := (bfl_marked_incoming M hM w t ht hB (b+1) (by omega) (by omega)).1 _
      |>.mpr (Or.inr hOld)
    exact ⟨F₁,hnF₁,hD₁,hF₁,(finish F₁ (bflOldPred w (b+1),b+1)
      (by change b+1≠b; omega) hD₁ hF₁ (bfl_single_gap_lower_labels C a b hpre)
      (fun _ h => h) ⟨hEq,hPar,hs⟩)⟩
  · have hr : b+1<t.last := by
      by_contra hh
      exact hs ((show b+1=t.last by omega) ▸ hz)
    obtain ⟨d,hd,hbd,hdz,hgap'⟩ := nextSelected_after C (b+1) t.last hz hr
    let F := F₁∪Finset.Ico (b+1) d
    have hD : Disjoint C F := bfl_double_gap_disjoint C a b d hac hgap hs hgap'
    have hF : ∀ v∈F,2≤v ∧ v<t.last := by
      intro v hv
      rcases Finset.mem_union.mp hv with H|H
      · exact hF₁ v H
      · have h := Finset.mem_Ico.mp H
        omega
    have hin : d-1∈F := Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    have hEq : (d-1,d)∈t.edges :=
      (bfl_marked_incoming M hM w t ht hB d (by omega) hdz).1 _ |>.mpr (Or.inl rfl)
    exact ⟨F,⟨hnF₁.choose,Finset.mem_union_left _ hnF₁.choose_spec⟩,hD,hF,
      (finish F (d-1,d) (by change d≠b; omega) hD hF
        (bfl_double_gap_lower_labels C a b d hb hpre) Finset.subset_union_left ⟨hEq,hin,hd⟩)⟩

end JSP960.RemovalTerminalLaw
