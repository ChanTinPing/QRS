module

public import RemovalTerminalLawEarlyTrackingBFLOneEscapeGain
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants

def BFLDenseBatch (M z : ℕ) (C : Finset ℕ) (E : Finset Edge) : Prop :=
  ∃ F : Finset ℕ, F.Nonempty ∧ Disjoint C F ∧ (∀ v∈F,2≤v ∧ v<z) ∧
    ((F.card≤M-1 ∧ (selectedInside C E).card+2*F.card+1≤(selectedInside (C∪F) E).card) ∨
      (selectedInside C E).card+2*F.card+2≤(selectedInside (C∪F) E).card)

theorem bfl_oneescape_more (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (ht : ladderRun emptyLadder w=some t)
    (hB : BFLBoundedWord M w) (hc : escapeCount w=1)
    (e : ℕ) (he : 2≤e) (hee : w[e-2]?=some .escape)
    (C : Finset ℕ) (hz : t.last∈C)
    (a b : ℕ) (ha : 2≤a) (hab : a<b) (hbz : b<t.last) (hac : a∉C) (hb : b∈C)
    (hpre : ∀ j<a,j∈C) (hgap : ∀ j,a<j → j<b → j∉C)
    (V : Finset Edge)
    (hV : ∀ ed∈V,ed∈t.edges ∧ ed.1∈Finset.Ico a b ∧ ed.2∈C ∧ ed.2=b)
    (hneed : (e=b ∧ 1≤V.card) ∨ 2≤V.card)
    (hpar : b+1∈C → bflOldPred w (b+1)∈Finset.Ico a b) :
    BFLDenseBatch M t.last C t.edges := by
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
      (selectedInside C t.edges).card+2*F.card+2≤(selectedInside (C∪F) t.edges).card := by
    have H := bfl_oneescape_gain M hM w t ht hB hc e he hee C F (insert q V) hD hF hprior (by
      intro ed hed
      rcases Finset.mem_insert.mp hed with rfl|hv
      · exact hq
      · exact ⟨(hV _ hv).1,hsub (hV _ hv).2.1,(hV _ hv).2.2.1⟩)
    obtain ⟨x,p⟩ := q
    rw [Finset.card_insert_of_notMem (notV x p hqb)] at H
    rcases hneed with ⟨heq,hm⟩|hm
    · have heF : e∉F := fun hh => Finset.disjoint_left.mp hD (heq.symm ▸ hb) hh
      rw [ite_eq_right heF] at H
      omega
    · split at H <;> omega
  by_cases hs : b+1∈C
  · have hPar := hpar hs
    have hne : b+1≠e := by
      intro hh
      have HO := (bfl_marked_incoming M hM w t ht hB (b+1) (by omega) (by omega)).2.1.mpr
        (hh.symm ▸ hee)
      have HP : bflOldPred w (b+1)=0 := by simp [bflOldPred,HO]
      have H := Finset.mem_Ico.mp hPar
      omega
    have hOld := bfl_oneescape_pred_some M hM w t ht hB hc e (b+1) he hee
      (by omega) (by omega) hne
    have hEq := (bfl_marked_incoming M hM w t ht hB (b+1) (by omega) (by omega)).1 _
      |>.mpr (Or.inr hOld)
    exact ⟨F₁,hnF₁,hD₁,hF₁,Or.inr (finish F₁ (bflOldPred w (b+1),b+1)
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
      Or.inr (finish F (d-1,d) (by change d≠b; omega) hD hF
        (bfl_double_gap_lower_labels C a b d hb hpre) Finset.subset_union_left ⟨hEq,hin,hd⟩)⟩

theorem bfl_oneescape_hinge_batch (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (ht : ladderRun emptyLadder w=some t)
    (hB : BFLBoundedWord M w) (hc : escapeCount w=1)
    (a : ℕ) (ha : 2≤a) (he : w[a-2]?=some .escape) (hbz : a+1<t.last)
    (C : Finset ℕ) (hz : t.last∈C) (haC : a∉C) (hbC : a+1∈C)
    (hpre : ∀ j<a,j∈C) :
    BFLDenseBatch M t.last C t.edges := by
  classical
  have hl := (ladder_count_exponents t w ht).1
  by_cases hs : a+2∈C
  · let F := Finset.Ico a (a+1)
    have haF : a∈F := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
    have hcard : F.card=1 := by simp [F]
    have hf : ∀ v∈F,2≤v ∧ v<t.last := by
      intro v hv
      have H := Finset.mem_Ico.mp hv
      omega
    have hD : Disjoint C F := bfl_single_gap_disjoint C a (a+1) haC (by omega)
    let V : Finset Edge := {(a,a+1),(a,a+2)}
    have hV : V.card=2 := by simp [V]
    have hp := (bfl_oneescape_successor_parents M hM w hB hc a ha he).2 (by omega)
    have H := bfl_oneescape_gain M hM w t ht hB hc a ha he C F V hD hf
      (bfl_single_gap_lower_labels C a (a+1) hpre) (by
        intro ed heV
        simp only [V,Finset.mem_insert,Finset.mem_singleton] at heV
        rcases heV with rfl|rfl
        · exact ⟨(bfl_marked_incoming M hM w t ht hB (a+1) (by omega) (by omega)).1 _
            |>.mpr (Or.inl (by omega)),haF,hbC⟩
        · exact ⟨(bfl_marked_incoming M hM w t ht hB (a+2) (by omega) (by omega)).1 _
            |>.mpr (Or.inr hp),haF,hs⟩)
    rw [ite_eq_left haF,hV] at H
    exact ⟨F,⟨a,haF⟩,hD,hf,Or.inl ⟨by omega,by omega⟩⟩
  · have hh : a+2<t.last := by
      by_contra hh
      exact hs ((show a+2=t.last by omega) ▸ hz)
    obtain ⟨d,hd,had,hdz,hgd⟩ := nextSelected_after C (a+2) t.last hz hh
    have H := bfl_oneescape_real_hinge M hM w t ht hB hc a d ha he had hdz
      (by intro v hv _ H
          have HH := oneescape_unique_index w hc _ _ H he
          omega) C haC hbC hd hpre
      (by intro j hj hj'
          by_cases hh : j=a+2
          · exact hh.symm ▸ hs
          · exact hgd j (by omega) hj')
    let F := Finset.Ico a (a+1) ∪ Finset.Ico (a+1+1) d
    refine ⟨F,H.1,H.2.1,?_,H.2.2⟩
    intro v hv
    rcases Finset.mem_union.mp hv with H|H <;> have H' := Finset.mem_Ico.mp H <;> omega

end JSP960.RemovalTerminalLaw
