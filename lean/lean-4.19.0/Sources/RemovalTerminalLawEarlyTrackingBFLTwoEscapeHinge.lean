module

public import RemovalTerminalLawEarlyTrackingBFLTwoEscapeMore
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants

set_option maxHeartbeats 700000 in
theorem bfl_twoescape_hinge_batch (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (ht : ladderRun emptyLadder w=some t)
    (hB : BFLBoundedWord M w) (hc : escapeCount w=2)
    (a : ℕ) (ha : 2≤a) (he : w[a-2]?=some .escape) (hbz : a+1<t.last)
    (hbD : a+1∉bflDefectRows w)
    (C : Finset ℕ) (hz : t.last∈C) (haC : a∉C) (hbC : a+1∈C)
    (hpre : ∀ j<a,j∈C) :
    BFLDenseBatch₂ t.last C t.edges := by
  classical
  have hl := (ladder_count_exponents t w ht).1
  have ha2n : w[a-1]?≠some .escape := by
    intro H
    apply hbD
    exact (bflDefectRows_mem w (a+1)).mpr ⟨by omega,by simpa only [show a+1-2=a-1 by omega] using H⟩
  have hp := (bfl_escape_next_parents M hM w hB a ha he (by omega) ha2n).2 (by omega)
  have hND : a+2∉bflDefectRows w := by
    intro h
    have H := (bfl_marked_incoming M hM w t ht hB (a+2) (by omega) (by omega)).2.1.mpr
      ((bflDefectRows_mem w _).mp h).2
    rw [hp] at H
    contradiction
  have hE : (a,a+1)∈t.edges :=
    (bfl_marked_incoming M hM w t ht hB (a+1) (by omega) (by omega)).1 _
      |>.mpr (Or.inl (by omega))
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
    have H := bfl_actual_defect_gain M hM w t ht hB C F V hD hf
      (bfl_single_gap_lower_labels C a (a+1) hpre) (by
        intro ed heV
        simp only [V,Finset.mem_insert,Finset.mem_singleton] at heV
        rcases heV with rfl|rfl
        · exact ⟨hE,haF,hbC⟩
        · exact ⟨(bfl_marked_incoming M hM w t ht hB (a+2) (by omega) (by omega)).1 _
            |>.mpr (Or.inr hp),haF,hs⟩)
    have hdef : (F∩bflDefectRows w).card≤1 := hcard ▸ Finset.card_le_card Finset.inter_subset_left
    rw [hV] at H
    exact ⟨F,⟨a,haF⟩,hD,hf,by omega⟩
  · have hh : a+2<t.last := by
      by_contra hh
      exact hs ((show a+2=t.last by omega) ▸ hz)
    obtain ⟨d,hd,had,hdz,hgd⟩ := nextSelected_after C (a+2) t.last hz hh
    let F := Finset.Ico a (a+1) ∪ Finset.Ico (a+1+1) d
    have hg : ∀ j,a<j → j<a+1 → j∉C := by omega
    have hD : Disjoint C F := bfl_double_gap_disjoint C a (a+1) d haC hg hs hgd
    have hf : ∀ v∈F,2≤v ∧ v<t.last := by
      intro v hv
      rcases Finset.mem_union.mp hv with H|H <;> have H' := Finset.mem_Ico.mp H <;> omega
    have haF : a∈F := Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩)
    have hdF : d-1∈F := Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    have G := bfl_marked_incoming M hM w t ht hB d (by omega) hdz
    let V : Finset Edge := {(a,a+1),(d-1,d)}
    have hV : V.card=2 := by simp [V,show a+1≠d by omega]
    have hVs (ed : Edge) (he : ed∈V) : ed∈t.edges ∧ ed.1∈F ∧ ed.2∈C := by
      simp only [V,Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl
      · exact ⟨hE,haF,hbC⟩
      · exact ⟨G.1 _ |>.mpr (Or.inl rfl),hdF,hd⟩
    have hprior := bfl_double_gap_lower_labels C a (a+1) d hbC hpre
    refine ⟨F,⟨a,haF⟩,hD,hf,?_⟩
    by_cases H : (F∩bflDefectRows w).card≤1
    · have HG := bfl_actual_defect_gain M hM w t ht hB C F V hD hf hprior hVs
      rw [hV] at HG
      omega
    · have hdN : d∉bflDefectRows w := fun he =>
        H (bflTwoEscape_defects_of_selected w hc C F hD d hd he)
      have hNot : ¬ F∩bflDefectRows w⊆({a} : Finset ℕ) := by
        intro HS
        apply H
        simpa using Finset.card_le_card HS
      rw [Finset.subset_iff] at hNot
      push Not at hNot
      obtain ⟨e,heF,hea⟩ := hNot
      obtain ⟨heF,heD⟩ := Finset.mem_inter.mp heF
      have he₀ : a+2≤e ∧ e<d := by
        rcases Finset.mem_union.mp heF with h|h
        · exfalso
          have H := Finset.mem_Ico.mp h
          exact hea (Finset.mem_singleton.mpr (by omega))
        · exact Finset.mem_Ico.mp h
      have he₁ : a+3≤e := by
        by_contra hh
        exact hND ((show e=a+2 by omega) ▸ heD)
      let x := bflOldPred w d
      have hx := bfl_nondefect_pred M hM w t ht hB d (by omega) hdz hdN
      have hEx := G.1 x |>.mpr (Or.inr hx)
      have hxlow := bfl_marked_cut w t ht e (by omega) ((bflDefectRows_mem w e).mp heD).2 x d hEx (by omega)
      have hxhi := (G.2.2 x hx).1
      have hxF : x∈F := Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
      have hnV : (x,d)∉V := by
        simp only [V,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,not_or]
        omega
      have HG := bfl_actual_defect_gain M hM w t ht hB C F (insert (x,d) V) hD hf hprior (by
        intro ed he
        rcases Finset.mem_insert.mp he with rfl|he
        · exact ⟨hEx,hxF,hd⟩
        · exact hVs ed he)
      rw [Finset.card_insert_of_notMem hnV,hV] at HG
      have H' := bflTwoEscape_defects_all w hc F
      omega

end JSP960.RemovalTerminalLaw
