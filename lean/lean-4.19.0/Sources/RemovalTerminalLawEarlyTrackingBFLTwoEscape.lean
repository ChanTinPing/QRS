module

public import RemovalTerminalLawEarlyTrackingBFLTwoEscapeHinge
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants

set_option maxHeartbeats 800000 in
theorem bfl_twoescape_find_batch (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (ht : ladderRun emptyLadder w=some t)
    (hB : BFLBoundedWord M w) (hc : escapeCount w=2)
    (hzN : t.last∉bflDefectRows w)
    (C : Finset ℕ) (h0 : 0∈C) (h1 : 1∈C) (hz : t.last∈C)
    (y : ℕ) (hy : y∈C) (hyE : (y,t.last)∈t.edges) (hye : w[y-1]?≠some .escape)
    (hmissing : ∃ a, 2≤a ∧ a<t.last ∧ a∉C) :
    BFLDenseBatch₂ t.last C t.edges := by
  classical
  let z := t.last
  let E := t.edges
  let P := bflOldPred w
  have hl : z=w.length+1 := by have HH := (ladder_count_exponents t w ht).1; omega
  let W := (Finset.Ico 2 z).filter (fun a => a∉C)
  obtain ⟨a₀,ha₀,haz₀,hac₀⟩ := hmissing
  let a := W.min' ⟨a₀,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha₀,haz₀⟩,hac₀⟩⟩
  obtain ⟨har,hac⟩ := Finset.mem_filter.mp (show a∈W from Finset.min'_mem W _)
  obtain ⟨ha,haz⟩ := Finset.mem_Ico.mp har
  obtain ⟨b,hb,hab,hbz,hgap⟩ := nextSelected_after C a z hz haz
  have hpre : ∀ j<a,j∈C := by
    intro j hj
    by_cases h2 : 2≤j
    · apply Classical.byContradiction
      intro hjc
      have hm : j∈W := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h2,by omega⟩,hjc⟩
      exact (Nat.not_lt_of_ge (Finset.min'_le W _ hm)) hj
    · have hj' : j=0∨j=1 := by omega
      rcases hj' with rfl|rfl <;> assumption
  let F := Finset.Ico a b
  have hf : ∀ v∈F,2≤v ∧ v<z := by
    intro v hv
    have H := Finset.mem_Ico.mp hv
    omega
  have hd : Disjoint C F := bfl_single_gap_disjoint C a b hac hgap
  have hn : F.Nonempty := ⟨a,Finset.mem_Ico.mpr ⟨le_rfl,hab⟩⟩
  have hC : b-1∈F := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have Hb := bfl_marked_incoming M hM w t ht hB b (by omega) hbz
  let D := bflDefectRows w
  have hp (h : b∉D) : olderLadderPred? w b=some (P b) :=
    bfl_nondefect_pred M hM w t ht hB b (by omega) hbz h
  have span (h : b∉D) : P b+2≤b := (Hb.2.2 _ (hp h)).1
  have q₁ : (b-1,b)∈E ∧ b-1∈F ∧ b∈C ∧ b=b :=
    ⟨Hb.1 _ |>.mpr (Or.inl rfl),hC,hb,rfl⟩
  let V : Finset Edge := {(b-1,b),(P b,b)}
  have vs (h : b∉bflDefectRows w) (hm : P b∈F) (ed : Edge) (hed : ed∈V) :
      ed∈E ∧ ed.1∈F ∧ ed.2∈C ∧ ed.2=b := by
    simp only [V,Finset.mem_insert,Finset.mem_singleton] at hed
    rcases hed with rfl|rfl
    · exact q₁
    · exact ⟨Hb.1 _ |>.mpr (Or.inr (hp h)),hm,hb,rfl⟩
  have vc (h : b∉bflDefectRows w) : V.card=2 := by
    have H := span h
    dsimp [V]
    rw [Finset.card_insert_of_notMem,Finset.card_singleton]
    simp only [Finset.mem_singleton,Prod.mk.injEq]
    omega
  have gain (T : Finset Edge) (hT : ∀ ed∈T,ed∈E ∧ ed.1∈F ∧ ed.2∈C ∧ ed.2=b) :=
    bfl_actual_defect_gain M hM w t ht hB C F T hd hf
      (bfl_single_gap_lower_labels C a b hpre)
      (fun ed hm => ⟨(hT ed hm).1,(hT ed hm).2.1,(hT ed hm).2.2.1⟩)
  have hs (ed : Edge) (h : ed∈({(b-1,b)} : Finset Edge)) :
      ed∈E ∧ ed.1∈F ∧ ed.2∈C ∧ ed.2=b := by
    obtain rfl := Finset.mem_singleton.mp h
    exact q₁
  let loss := (F∩D).card
  have hall : loss≤2 := bflTwoEscape_defects_all w hc F
  by_cases hzL : loss=0
  · have H := gain _ hs
    rw [Finset.card_singleton] at H
    change _≤_+loss at H
    exact ⟨F,hn,hd,hf,by omega⟩
  have heF : (F∩D).Nonempty := Finset.card_pos.mp (by omega)
  by_cases hbD : b∈D
  · have hbl : b<z := by
      apply Classical.byContradiction
      intro H
      have Heq : b=t.last := by change b=z; omega
      change b∈bflDefectRows w at hbD
      exact hzN (Heq ▸ hbD)
    have hN : b+1∉D := by
      intro hN
      obtain ⟨v,hv⟩ := heF
      obtain ⟨hvF,hvD⟩ := Finset.mem_inter.mp hv
      have HV := Finset.mem_Ico.mp hvF
      have hsub : ({b,b+1,v} : Finset ℕ)⊆D := by
        intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl|rfl <;> assumption
      have hh : ({b,b+1,v} : Finset ℕ).card=3 := by
        simp [show b≠v by omega,show b+1≠v by omega]
      have hd := Finset.card_le_card hsub
      rw [hh,bflDefectRows_card,hc] at hd
      omega
    apply bfl_twoescape_more M hM w t ht hB hc C hz a b ha hab hbl hac hb hpre hgap _ hs
      (Or.inl ⟨hbD,by simp⟩)
    intro _
    have hnee : w[b-1]?≠some .escape := by
      intro he
      exact hN ((bflDefectRows_mem w _).mpr
        ⟨by omega,by simpa only [show b+1-2=b-1 by omega] using he⟩)
    have H := (bfl_escape_next_parents M hM w hB b (by omega)
      ((bflDefectRows_mem w b).mp hbD).2 (by omega) hnee).1
    simpa only [bflOldPred,H,Option.getD_some] using hC
  · by_cases hPB : P b∈F
    · by_cases hsmall : loss≤1
      · have H := gain V (vs hbD hPB)
        rw [vc hbD] at H
        change _≤_+loss at H
        exact ⟨F,hn,hd,hf,by omega⟩
      · have hbl : b<z := by
          apply Classical.byContradiction
          intro H
          have H' : b=z := by omega
          have HH := Hb.1 y |>.mp (H'.symm ▸ hyE)
          rw [hp hbD] at HH
          exact Finset.disjoint_left.mp hd hy (by rcases HH with H|H; all_goals
            first | simpa [H] using hC | simpa [←Option.some.inj H] using hPB)
        apply bfl_twoescape_more M hM w t ht hB hc C hz a b ha hab hbl hac hb hpre hgap
          V (vs hbD hPB) (Or.inr (vc hbD).ge)
        intro hSel
        have hN : b+1∉D := by
          intro H
          exact hsmall (bflTwoEscape_defects_of_selected w hc C F hd (b+1) hSel H)
        rcases bfl_nondefect_next M hM w t ht hB b (by omega) hbl hN with H|H
        · rwa [H]
        · rwa [H]
    · have hlt : P b<a := by
        apply Classical.byContradiction
        intro HH
        have H := span hbD
        exact hPB (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
      obtain ⟨e,he⟩ := heF
      obtain ⟨heF,heD⟩ := Finset.mem_inter.mp he
      have hmem := Finset.mem_Ico.mp heF
      have hee := ((bflDefectRows_mem w e).mp heD).2
      obtain ⟨hea,hbb,hx⟩ := bfl_escape_overjump_is_hinge M hM w t ht hB a e b (P b)
        ha hmem.1 hmem.2 hbz hee (hp hbD) hlt
      have hee' : w[a-2]?=some .escape := hea ▸ hee
      have hye' : y≠a-1 := by
        intro HH
        exact hye (by simpa only [HH,show a-1-1=a-2 by omega] using hee')
      have hbl := bfl_oneescape_hinge_not_terminal M hM w t ht hB a b y ha hbb hbz
        (by rw [←hx]; exact hp hbD) C hac hy hyE hye'
      exact bfl_twoescape_hinge_batch M hM w t ht hB hc a ha hee' (by omega)
        (by simpa only [hbb] using hbD) C hz hac (by simpa only [hbb] using hb) hpre

theorem bfl_twoescape_outer_backward_balanced (M : ℕ) (hM : 3≤M)
    (w : List LadderLetter) (t : LadderState) (ht : ladderRun emptyLadder w=some t)
    (hB : BFLBoundedWord M w) (hc : escapeCount w=2) (hlen : w.length=M+1)
    (y : ℕ) (hyE : (y,t.last)∈t.edges) (hye : w[y-1]?≠some .escape) :
    let U := bflOuterFree t.last y
    let E := bflOuterEdges t y
    ∀ C⊆U, U.card*(selectedInside (bflOuterRoots t.last y∪C) E).card≤E.card*C.card := by
  have hz := (ladder_count_exponents t w ht).1
  have hIn := bfl_marked_incoming M hM w t ht hB t.last (by omega) le_rfl
  have hy := hIn.1 y |>.mp hyE
  have hRange : 2≤y ∧ y<t.last := by
    rcases hy with H|H
    · omega
    · obtain ⟨hh,H'⟩ := hIn.2.2 y H
      split at H' <;> omega
  have hlast : w.getLast?≠some .escape := by
    rcases hB.2.2 with ⟨h,_⟩|⟨h,_,_⟩|⟨_,_,h⟩
    · omega
    · omega
    · exact h hlen
  have hzN : t.last∉bflDefectRows w := by
    intro H
    have hh := ((bflDefectRows_mem w _).mp H).2
    exact hlast (by rwa [List.getLast?_eq_getElem?,show w.length-1=t.last-2 by omega])
  exact bfl_twoescape_outer_balance_from_batches M hM w t ht hc hlen y hRange.1 hRange.2 hyE
    (fun C h0 h1 hy hz ha =>
      bfl_twoescape_find_batch M hM w t ht hB hc hzN C h0 h1 hz y hy hyE hye ha)

end JSP960.RemovalTerminalLaw
