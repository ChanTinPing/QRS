module

public import BookPrivateCavityBFLForwardExceptionalRole
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators

def regularRoleRoots (b k : ℕ) : Finset ℕ := Finset.range (b+1) ∪ {b+k+2}
def regularRoleProxy (s : LadderState) : LadderState := ladderAppend s none
def regularRoleTargetLabel (b k i : ℕ) : ℕ := if i≤b then i else b+k+2

theorem regularRoleProxy_good (s : LadderState) (hs : LadderGood s) :
    LadderGood (regularRoleProxy s) := (ladderAppend_good_count s none hs (by simp)).1

theorem regularRole_target_label_image (b k : ℕ) :
    (Finset.range (b+2)).image (regularRoleTargetLabel b k) = regularRoleRoots b k := by
  ext i
  simp only [regularRoleRoots, Finset.mem_image,Finset.mem_range,Finset.mem_union,Finset.mem_singleton]
  constructor
  · rintro ⟨i,hi,rfl⟩
    unfold regularRoleTargetLabel
    split
    · omega
    · simp
  · rintro (h | rfl)
    · exact ⟨i,by omega,by simp [regularRoleTargetLabel,show i≤b by omega]⟩
    · exact ⟨b+1,by omega,by simp [regularRoleTargetLabel]⟩

theorem regularRole_target_label_injective (b k : ℕ) :
    Set.InjOn (regularRoleTargetLabel b k) ↑(Finset.range (b+2)) := by
  intro i hi j hj he
  simp only [Finset.mem_coe,Finset.mem_range] at hi hj
  unfold regularRoleTargetLabel at he
  split at he <;> split at he <;> omega

theorem regularRoleProxy_edge_map (s : LadderState) (hs : LadderGood s) (k : ℕ) :
    let b := s.last; let f := regularRoleTargetLabel b k;
    (regularRoleProxy s).edges.image (fun e => (f e.1,f e.2)) =
      insert (b,b+k+2) s.edges := by
  let b := s.last
  let f := regularRoleTargetLabel b k
  have hId (i : ℕ) (hi : i≤b) : f i=i := by simp [f,regularRoleTargetLabel,hi]
  have h1 : f (b+1)=b+k+2 := by simp [f,regularRoleTargetLabel]
  have hOld : s.edges.image (fun e : Edge => (f e.1,f e.2)) = s.edges := by
    rw [show (s.edges.image fun e : Edge => (f e.1,f e.2))=s.edges.image id by
      apply Finset.image_congr
      intro e he
      have hv := hs.2.1 e he
      exact Prod.ext (hId e.1 (hv.1.le.trans hv.2)) (hId e.2 hv.2), Finset.image_id]
  change (insert (b,b+1) s.edges).image (fun e => (f e.1,f e.2))=_
  rw [Finset.image_insert,hOld]
  simp only [hId b le_rfl,h1]
  rfl

set_option maxHeartbeats 1000000 in
theorem regular_role_root_edges_whole_suffix (s t u v : LadderState)
    (c : LadderLetter) (k : ℕ) (w : List LadderLetter) (hs : LadderGood s)
    (hstep : ladderStep s c=some t) (h : ladderRun t (.one :: List.replicate k .zero)=some u)
    (hw : ladderRun u w=some v) :
    let b := s.last; let I := regularRoleRoots b k;
    v.edges.filter (fun e => e.1∈I ∧ e.2∈I) = insert (b,b+k+2) s.edges := by
  let b := s.last
  let I := regularRoleRoots b k
  have ht := ladderStep_good_count _ _ _ hs hstep
  have hb : t.last=b+1 := ht.2.1
  have htg := (ladderRun_good_count _ _ _ ht.1 h).1
  obtain ⟨hu,hE⟩ := ladder_one_zero_tail_edges t u k ht.1 (by have H:=hs.1; omega) h
  have hI (i : ℕ) : i∈I ↔ i≤b ∨ i=b+k+2 := by simp [I,regularRoleRoots,or_comm]
  dsimp only
  ext e
  change e∈v.edges.filter (fun e => e.1∈I ∧ e.2∈I) ↔ _
  simp only [Finset.mem_filter,Finset.mem_insert]
  rw [hI,hI]
  constructor
  · rintro ⟨he,hr1,hr2⟩
    have h2 : e.2≤u.last := by omega
    have he' := (ladderRun_edges_old_only u v w htg hw e h2).mp he
    rcases (hE e).mp he' with hOld | ⟨hLt,hLe,hN|hN⟩
    · have H := (ht.1.2.1 e hOld).2
      exact Or.inr (ladderStep_only_new_larger_endpoint s t c hstep e hOld (by omega))
    · omega
    · exact Or.inl (Prod.ext (by omega) (by omega))
  · rintro (rfl|he)
    · have hLive : (b,b+k+2)∈u.edges := (hE _).mpr (Or.inr ⟨by simp; omega,by simp; omega,Or.inr (by simp; omega)⟩)
      exact ⟨ladderRun_edges_mono _ _ _ hw hLive,Or.inl le_rfl,Or.inr rfl⟩
    · have hL := (ladderRun_edges_mono _ _ _ hw)
        ((ladderRun_edges_mono _ _ _ h) (ladderStep_edges_mono _ _ _ hstep he))
      have h' := hs.2.1 e he
      exact ⟨hL,Or.inl (h'.1.le.trans h'.2),Or.inl h'.2⟩

set_option maxHeartbeats 1700000 in
theorem regular_side_role_numerator_exact {N : ℕ} (s t u v : LadderState) (c : LadderLetter)
    (k : ℕ) (w : List LadderLetter) (hs : LadderGood s)
    (hstep : ladderStep s c=some t) (h : ladderRun t (.one :: List.replicate k .zero)=some u)
    (hw : ladderRun u w=some v) (a b : Fin N) (T : Finset Offer) (g : Graph) :
    let P := regularRoleProxy s;
    let ht := (ladderStep_good_count _ _ _ hs hstep).1;
    let hu := (ladderRun_good_count _ _ _ ht h).1;
    let hv := (ladderRun_good_count _ _ _ hu hw).1;
    let I := regularRoleRoots s.last k;
    let f := regularRoleTargetLabel s.last k;
    bflRoleNumerator v hv.1 N a b T g (s.last,s.last+k+2) =
      ∑ e∈ladderLiveRoster P (regularRoleProxy_good s hs).1 N a b g,
        ((trackingWedges T g (canonicalEdge (bflVertex P e s.last)
          (bflVertex P e (s.last+1)))).card:ℝ) *
        ((fullSideLadderRoster v hv I (sideRoleChooseRoot P f e) g).card:ℝ) := by
  dsimp only
  let P := regularRoleProxy s
  let f := regularRoleTargetLabel s.last k
  let I := regularRoleRoots s.last k
  have hP := regularRoleProxy_good s hs
  have hpL : P.last=s.last+1 := rfl
  have ht := (ladderStep_good_count _ _ _ hs hstep).1
  have hu := (ladderRun_good_count _ _ _ ht h).1
  have hv := (ladderRun_good_count _ _ _ hu hw).1
  have hLt := (ladderStep_good_count _ _ _ hs hstep).2.1
  have hLu := (ladderRun_good_count _ _ _ ht h).2.1
  simp only [List.length_cons,List.length_replicate] at hLu
  have hLv := (ladderRun_good_count _ _ _ hu hw).2.1
  have hMap : ∀ i≤P.last,f i≤v.last := by
    intro i _
    unfold f regularRoleTargetLabel
    split <;> omega
  have hIn : Set.InjOn f ↑(Finset.range (P.last+1)) := by
    rw [hpL]; exact regularRole_target_label_injective s.last k
  have h0 : f 0=0 := by simp [f,regularRoleTargetLabel]
  have h1 : f 1=1 := by simp [f,regularRoleTargetLabel,hs.1]
  have hI : (Finset.range (P.last+1)).image f=I := by
    rw [hpL]; exact regularRole_target_label_image s.last k
  have hEdge : P.edges.image (fun e => (f e.1,f e.2)) =
      v.edges.filter (fun e => e.1∈I ∧ e.2∈I) :=
    (regularRoleProxy_edge_map s hs k).trans
      (regular_role_root_edges_whole_suffix s t u v c k w hs hstep h hw).symm
  have hE : (s.last,s.last+1)∈P.edges := Finset.mem_insert_self ..
  have H := side_role_weighted_fiber_exact P v hP hv f hMap hIn h0 h1 I hI hEdge a b T g
    (sideRoleChooseRoot P f) (sideRoleChooseRoot_spec P f hIn) (s.last,s.last+1) hE
  simpa only [Prod.fst,Prod.snd,show f s.last=s.last by simp [f,regularRoleTargetLabel],
    show f (s.last+1)=s.last+k+2 by simp [f,regularRoleTargetLabel]] using H

end JSP960.BookPrivateCavity

