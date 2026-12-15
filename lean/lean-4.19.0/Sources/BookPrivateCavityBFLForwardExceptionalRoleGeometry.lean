import BookPrivateCavityBFLForwardSideAll
import RemovalTerminalLawEarlyTrackingBFLSignedCovariance

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

def exceptionalRoleRoots (b k : ℕ) : Finset ℕ :=
  Finset.range (b+1) ∪ {b+2,b+k+4}

def exceptionalRoleProxy (s : LadderState) : LadderState :=
  ladderAppend (ladderAppend s none) none

def exceptionalRoleTargetLabel (b k i : ℕ) : ℕ :=
  if i≤b then i else if i=b+1 then b+2 else b+k+4

theorem exceptional_role_target_label_image (b k : ℕ) :
    (Finset.range (b+3)).image (exceptionalRoleTargetLabel b k) = exceptionalRoleRoots b k := by
  ext i
  simp only [exceptionalRoleRoots, Finset.mem_image,Finset.mem_range,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨i,hi,rfl⟩
    unfold exceptionalRoleTargetLabel
    split
    · omega
    · split <;> simp
  · rintro (h | rfl | rfl)
    · exact ⟨i,by omega,by simp [exceptionalRoleTargetLabel,show i≤b by omega]⟩
    · exact ⟨b+1,by omega,by simp [exceptionalRoleTargetLabel]⟩
    · exact ⟨b+2,by omega,by simp [exceptionalRoleTargetLabel,show ¬b+2≤b by omega,show b+2≠b+1 by omega]⟩

theorem exceptional_role_target_label_injective (b k : ℕ) :
    Set.InjOn (exceptionalRoleTargetLabel b k) ↑(Finset.range (b+3)) := by
  intro i hi j hj he
  simp only [Finset.mem_coe,Finset.mem_range] at hi hj
  unfold exceptionalRoleTargetLabel at he
  split at he <;> split at he <;> (try split at he) <;> (try split at he) <;> omega

set_option maxHeartbeats 1000000 in
theorem exceptional_role_root_edges (s t : LadderState) (k : ℕ) (hs : LadderGood s)
    (hr : ladderRun s (.escape :: .one :: .one :: .one :: List.replicate k .zero) = some t) :
    let b := s.last; let I := exceptionalRoleRoots b k;
    t.edges.filter (fun e => e.1∈I ∧ e.2∈I) =
      insert (b+2,b+k+4) (insert (b,b+2) s.edges) := by
  let b := s.last
  let I := exceptionalRoleRoots b k
  let u := ladderAppend s none
  let v := ladderAppend u (some b)
  let w := ladderAppend v (some (b+1))
  have hu : ladderStep s .escape=some u := rfl
  have hv : ladderStep u .one=some v := rfl
  have hw : ladderStep v .one=some w := rfl
  have hU := (ladderStep_good_count s u .escape hs hu).1
  have hV := (ladderStep_good_count u v .one hU hv).1
  have hW := (ladderStep_good_count v w .one hV hw).1
  have hwl : w.last=b+3 := rfl
  have hRest : ladderRun w (.one :: List.replicate k .zero)=some t := by
    simpa only [ladderRun,hu,hv,hw,Option.some_bind] using hr
  obtain ⟨ht,H⟩ := ladder_one_zero_tail_edges w t k hW (by rw [hwl]; omega) hRest
  have hI (x : ℕ) : x∈I ↔ x≤b ∨ x=b+2 ∨ x=b+k+4 := by simp only [I,exceptionalRoleRoots,Finset.mem_union,Finset.mem_range,
      Nat.lt_succ_iff,Finset.mem_insert,Finset.mem_singleton]
  have hOld (e : Edge) : e∈w.edges ↔ e=(b+1,b+3) ∨ e=(b+2,b+3) ∨
      e=(b,b+2) ∨ e=(b+1,b+2) ∨ e=(b,b+1) ∨ e∈s.edges := by
    change e∈insert (b+1,b+3) (insert (b+2,b+3) (insert (b,b+2)
      (insert (b+1,b+2) (insert (b,b+1) s.edges)))) ↔ _
    simp only [Finset.mem_insert]
  dsimp only
  ext e
  change e∈t.edges.filter (fun e => e.1∈I ∧ e.2∈I) ↔ _
  rw [Finset.mem_filter,H e,hOld e,hI,hI,hwl]
  simp only [Finset.mem_insert]
  constructor
  · rintro ⟨he,h₁,h₂⟩
    rcases he with (rfl|rfl|rfl|rfl|rfl|he) | ⟨hL,hU,hE|hE⟩
    · simp only [Prod.fst,Prod.snd] at h₁ h₂
      omega
    · simp only [Prod.fst,Prod.snd] at h₁ h₂
      omega
    · exact Or.inr (Or.inl rfl)
    · simp only [Prod.fst,Prod.snd] at h₁ h₂
      omega
    · simp only [Prod.fst,Prod.snd] at h₁ h₂
      omega
    · exact Or.inr (Or.inr he)
    · omega
    · exact Or.inl (Prod.ext (by omega) (by omega))
  · rintro (rfl|rfl|he)
    · refine ⟨Or.inr ⟨?_,?_,Or.inr rfl⟩,?_⟩ <;> simp <;> omega
    · exact ⟨Or.inl (Or.inr (Or.inr (Or.inl rfl))),Or.inl le_rfl,Or.inr (Or.inl rfl)⟩
    · have h := hs.2.1 e he
      exact ⟨Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he))))),
        Or.inl (h.1.le.trans h.2),Or.inl h.2⟩

theorem ladderRun_edges_old_only (s t : LadderState) (w : List LadderLetter) (hs : LadderGood s)
    (hr : ladderRun s w=some t) (e : Edge) (he : e.2≤s.last) :
    e∈t.edges ↔ e∈s.edges := by
  refine ⟨?_, fun hh => ladderRun_edges_mono _ _ _ hr hh⟩
  induction w generalizing s with
  | nil =>
    simp only [ladderRun,Option.some.injEq] at hr
    subst t
    exact id
  | cons c w ih =>
    intro hE
    cases hstep : ladderStep s c with
    | none => simp [ladderRun,hstep] at hr
    | some u =>
      have H := ladderStep_good_count _ _ _ hs hstep
      have hu : e.2≤u.last := by omega
      have hu' : ladderRun u w=some t := by simpa [ladderRun,hstep] using hr
      exact ladderStep_only_new_larger_endpoint s u c hstep e (ih u H.1 hu' hu hE) he

theorem exceptional_role_root_edges_whole_suffix (s t u : LadderState) (k : ℕ)
    (w : List LadderLetter) (hs : LadderGood s)
    (hr : ladderRun s (.escape :: .one :: .one :: .one :: List.replicate k .zero) = some t)
    (hw : ladderRun t w = some u) :
    let b := s.last; let I := exceptionalRoleRoots b k;
    u.edges.filter (fun e => e.1∈I ∧ e.2∈I) =
      insert (b+2,b+k+4) (insert (b,b+2) s.edges) := by
  have H := ladderRun_good_count _ _ _ hs hr
  have hl : t.last=s.last+k+4 := by
    have := H.2.1
    simp only [List.length_cons,List.length_replicate] at this
    omega
  have hEq : u.edges.filter (fun e => e.1∈exceptionalRoleRoots s.last k ∧ e.2∈exceptionalRoleRoots s.last k) =
    t.edges.filter (fun e => e.1∈exceptionalRoleRoots s.last k ∧ e.2∈exceptionalRoleRoots s.last k) := by
    ext e
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hE,h1,h2⟩
    · have h2' : e.2≤t.last := by
        simp only [exceptionalRoleRoots,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton] at h2
        omega
      exact ⟨(ladderRun_edges_old_only t u w H.1 hw e h2').mp hE,h1,h2⟩
    · exact ⟨ladderRun_edges_mono _ _ _ hw hE,h1,h2⟩
  exact hEq.trans (exceptional_role_root_edges s t k hs hr)

theorem exceptionalRoleProxy_good (s : LadderState) (hs : LadderGood s) :
    LadderGood (exceptionalRoleProxy s) := by
  have H := (ladderAppend_good_count s none hs (by simp)).1
  exact (ladderAppend_good_count (ladderAppend s none) none H (by simp)).1

theorem exceptionalRoleProxy_edge_map (s : LadderState) (hs : LadderGood s) (k : ℕ) :
    let b := s.last
    let f := exceptionalRoleTargetLabel b k
    (exceptionalRoleProxy s).edges.image (fun e => (f e.1,f e.2)) =
      insert (b+2,b+k+4) (insert (b,b+2) s.edges) := by
  let b := s.last
  let f := exceptionalRoleTargetLabel b k
  have hId (i : ℕ) (hi : i≤b) : f i=i := by simp [f,exceptionalRoleTargetLabel,hi]
  have h1 : f (b+1)=b+2 := by
    dsimp [f]
    rw [exceptionalRoleTargetLabel,if_neg (by omega),if_pos rfl]
  have h2 : f (b+2)=b+k+4 := by
    dsimp [f]
    rw [exceptionalRoleTargetLabel,if_neg (by omega),if_neg (by omega)]
  have hOld : s.edges.image (fun e : Edge => (f e.1,f e.2)) = s.edges := by
    rw [show (s.edges.image fun e : Edge => (f e.1,f e.2))=s.edges.image id by
      apply Finset.image_congr
      intro e he
      have hv := hs.2.1 e he
      exact Prod.ext (hId e.1 (hv.1.le.trans hv.2)) (hId e.2 hv.2), Finset.image_id]
  change (insert (b+1,b+2) (insert (b,b+1) s.edges)).image (fun e => (f e.1,f e.2))=_
  rw [Finset.image_insert,Finset.image_insert,hOld]
  simp only [hId b le_rfl,h1,h2]
  rfl

end JSP960.BookPrivateCavity

