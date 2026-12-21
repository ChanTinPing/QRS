module

public import RemovalTerminalLawEarlyTrackingBFLOneEscapeMore
public import RemovalTerminalLawEarlyTrackingBFLOneEscapeBalance
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants

set_option maxHeartbeats 800000 in
theorem bfl_oneescape_find_batch (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (ht : ladderRun emptyLadder w=some t)
    (hB : BFLBoundedWord M w) (hc : escapeCount w=1)
    (e : ℕ) (he : 2≤e) (hee : w[e-2]?=some .escape) (hez : e<t.last)
    (C : Finset ℕ) (h0 : 0∈C) (h1 : 1∈C) (hz : t.last∈C)
    (y : ℕ) (hy : y∈C) (hyE : (y,t.last)∈t.edges) (hye : y≠e-1)
    (hmissing : ∃ a, 2≤a ∧ a<t.last ∧ a∉C) :
    BFLDenseBatch M t.last C t.edges := by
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
  have hcard : F.card=b-a := by simp [F,Nat.card_Ico]
  have hC : b-1∈F := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have Hb := bfl_marked_incoming M hM w t ht hB b (by omega) hbz
  have hp (h : b≠e) : olderLadderPred? w b=some (P b) :=
    bfl_oneescape_pred_some M hM w t ht hB hc e b he hee (by omega) hbz h
  have span (h : b≠e) : P b+2≤b ∧ b≤P b+M := by
    have H := Hb.2.2 _ (hp h)
    refine ⟨H.1,?_⟩
    have H' := H.2
    split at H' <;> omega
  have q₁ : (b-1,b)∈E ∧ b-1∈F ∧ b∈C ∧ b=b :=
    ⟨Hb.1 _ |>.mpr (Or.inl rfl),hC,hb,rfl⟩
  let V : Finset Edge := {(b-1,b),(P b,b)}
  have vs (h : b≠e) (hm : P b∈F) (ed : Edge) (hed : ed∈V) :
      ed∈E ∧ ed.1∈F ∧ ed.2∈C ∧ ed.2=b := by
    simp only [V,Finset.mem_insert,Finset.mem_singleton] at hed
    rcases hed with rfl|rfl
    · exact q₁
    · exact ⟨Hb.1 _ |>.mpr (Or.inr (hp h)),hm,hb,rfl⟩
  have vc (h : b≠e) : V.card=2 := by
    have H := (span h).1
    dsimp [V]
    rw [Finset.card_insert_of_notMem,Finset.card_singleton]
    simp only [Finset.mem_singleton,Prod.mk.injEq]
    omega
  have gain (T : Finset Edge) (hT : ∀ ed∈T,ed∈E ∧ ed.1∈F ∧ ed.2∈C ∧ ed.2=b) :=
    bfl_oneescape_gain M hM w t ht hB hc e he hee C F T hd hf
      (bfl_single_gap_lower_labels C a b hpre)
      (fun ed hm => ⟨(hT ed hm).1,(hT ed hm).2.1,(hT ed hm).2.2.1⟩)
  by_cases hE : e∈F
  · have hbe : b≠e := fun H => Finset.disjoint_left.mp hd hb (H ▸ hE)
    by_cases hPB : P b∈F
    · by_cases hshort : b-a≤M-1
      · have H := gain V (vs hbe hPB)
        rw [vc hbe,ite_eq_left hE] at H
        exact ⟨F,hn,hd,hf,Or.inl ⟨by omega,by omega⟩⟩
      · have hbl : b<z := by
          apply Classical.byContradiction
          intro H
          have H' : b=z := by omega
          have HH := Hb.1 y |>.mp (H'.symm ▸ hyE)
          rw [hp hbe] at HH
          exact Finset.disjoint_left.mp hd hy (by rcases HH with H|H; all_goals
            first | simpa [H] using hC | simpa [←Option.some.inj H] using hPB)
        apply bfl_oneescape_more M hM w t ht hB hc e he hee C hz a b ha hab hbl hac hb
          hpre hgap V (vs hbe hPB) (Or.inr (vc hbe).ge)
        intro _
        have Hn : b+1≠e := by have hh := Finset.mem_Ico.mp hE; omega
        have H := bfl_marked_step M hM w hB b (by omega) (by omega)
        have H' := bfl_oneescape_pred_some M hM w t ht hB hc e (b+1) he hee
          (by omega) (by omega) Hn
        rw [H',hp hbe] at H
        have hi : b-1<w.length := by omega
        cases hletter : w[b-1] with
        | escape => simp [hletter] at H
        | one =>
          simp [hletter] at H
          rwa [H]
        | zero =>
          simp [hletter] at H
          rwa [H]
    · have hlt : P b<a := by
        apply Classical.byContradiction
        intro hh
        have H := (span hbe).1
        exact hPB (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
      have hmem := Finset.mem_Ico.mp hE
      obtain ⟨hea,hbb,hx⟩ := bfl_oneescape_overjump_is_hinge M hM w t ht hB hc a e b (P b)
        ha hmem.1 hmem.2 hbz hee (hp hbe) hlt
      have hbl := bfl_oneescape_hinge_not_terminal M hM w t ht hB a b y ha hbb hbz
        (by rw [←hx]; exact hp hbe) C hac hy hyE (by simpa [hea] using hye)
      exact bfl_oneescape_hinge_batch M hM w t ht hB hc a ha (hea ▸ hee)
        (by omega) C hz hac (by simpa [hbb] using hb) hpre
  · have hs (ed : Edge) (h : ed∈({(b-1,b)} : Finset Edge)) :
        ed∈E ∧ ed.1∈F ∧ ed.2∈C ∧ ed.2=b := by
      obtain rfl := Finset.mem_singleton.mp h
      exact q₁
    by_cases hshort : b-a≤M-1
    · have H := gain _ hs
      rw [ite_eq_right hE,Finset.card_singleton] at H
      exact ⟨F,hn,hd,hf,Or.inl ⟨by omega,by omega⟩⟩
    · by_cases hbe : b=e
      · apply bfl_oneescape_more M hM w t ht hB hc e he hee C hz a b ha hab
          (by omega) hac hb hpre hgap _ hs (Or.inl ⟨hbe.symm,by simp⟩)
        intro _
        have H := (bfl_oneescape_successor_parents M hM w hB hc e he hee).1 (by omega)
        have H' : olderLadderPred? w (b+1)=some (b-1) := by simpa [hbe] using H
        simpa only [bflOldPred,H',Option.getD_some] using hC
      · have H := span hbe
        have hm : P b∈F := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
        have hG := gain V (vs hbe hm)
        rw [vc hbe,ite_eq_right hE] at hG
        exact ⟨F,hn,hd,hf,Or.inr (by omega)⟩

/-- The one-escape outer backward branch of BFL's balance lemma.
The unique escape index is explicit here; the next theorem recovers it from the word. -/
theorem bfl_oneescape_outer_backward_balanced_at (M : ℕ) (hM : 3≤M)
    (w : List LadderLetter) (t : LadderState) (ht : ladderRun emptyLadder w=some t)
    (hB : BFLBoundedWord M w) (hc : escapeCount w=1) (hlen : w.length=2*M)
    (e : ℕ) (he : 2≤e) (hee : w[e-2]?=some .escape) (hez : e<t.last)
    (y : ℕ) (hyE : (y,t.last)∈t.edges) (hye : y≠e-1) :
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
  exact bfl_oneescape_outer_balance_from_batches M hM w t ht hc hlen y hRange.1 hRange.2 hyE
    (fun C h0 h1 hy hz ha =>
      bfl_oneescape_find_batch M hM w t ht hB hc e he hee hez C h0 h1 hz y hy hyE hye ha)

theorem bfl_oneescape_outer_backward_balanced (M : ℕ) (hM : 3≤M)
    (w : List LadderLetter) (t : LadderState) (ht : ladderRun emptyLadder w=some t)
    (hB : BFLBoundedWord M w) (hc : escapeCount w=1) (hlen : w.length=2*M)
    (y : ℕ) (hyE : (y,t.last)∈t.edges) (hye : w[y-1]?≠some .escape) :
    let U := bflOuterFree t.last y
    let E := bflOuterEdges t y
    ∀ C⊆U, U.card*(selectedInside (bflOuterRoots t.last y∪C) E).card≤E.card*C.card := by
  have hm : .escape∈w := by
    apply Classical.byContradiction
    intro h
    have hn : w.filter (·=.escape)=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      by_cases H : x=.escape
      · exact (h (H ▸ hx)).elim
      · simp [H]
    unfold escapeCount at hc
    rw [hn] at hc
    simp at hc
  obtain ⟨i,hi,hget⟩ := List.mem_iff_getElem.mp hm
  have hii : w[i]?=some .escape := List.getElem?_eq_some_iff.mpr ⟨hi,hget⟩
  have hlast : w.getLast?≠some .escape := by
    rcases hB.2.2 with ⟨h,_⟩|⟨_,_,h⟩|⟨h,_,_⟩
    · omega
    · exact h hlen
    · omega
  have his : i+1<w.length := by
    apply Classical.byContradiction
    intro hn
    have hidx : w.length-1=i := by omega
    exact hlast (by rwa [List.getLast?_eq_getElem?,hidx])
  have hz := (ladder_count_exponents t w ht).1
  refine bfl_oneescape_outer_backward_balanced_at M hM w t ht hB hc hlen (i+2) (by omega)
    (by simpa only [Nat.add_sub_cancel] using hii) (by omega) y hyE ?_
  intro H
  exact hye (show w[y-1]?=some .escape by
    have H' : y-1=i := by omega
    rwa [H'])

end JSP960.RemovalTerminalLaw
