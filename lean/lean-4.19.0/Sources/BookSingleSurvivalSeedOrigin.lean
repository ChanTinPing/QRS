module

public import BookSingleSurvivalRegisteredSupport
@[expose] public section

/-! The ordinary no-repeat lemma intentionally weakens its output; the
short scaffold must additionally know where its seed and rank-zero labels
came from. The tracked stopping proof reuses the same clean geometry. -/
namespace JSP960.BookSingleSurvival.SeedOrigin
open TerminalInvariants RemovalProcess Catalog Eager Visits BirthLedger OwnerLedger
open Chronological JSP960.BookJointSurvival
open scoped List
universe u v
noncomputable section
variable {O : Type u} {C : Type v} (A : Spec O C)
variable {seed : Finset Edge} {initial : Finset Nat}

/-- An initial label is the only possible known label of rank zero;
the seed support itself never changes. -/
def Origin (seed : Finset Edge) (initial : Finset Nat) (S : CleanState) : Prop :=
  S.data.seed = seed ∧ ∀ x ∈ S.known, S.data.rank x = 0 → x ∈ initial

theorem origin_fresh {S : CleanState} (h : Origin seed initial S)
    {z a b : Nat} {hz : z ∉ S.known} {ha : a ∈ S.known} {hb : b ∈ S.known} {hab : a ≠ b} :
    Origin seed initial (enrollFresh S z a b hz ha hb hab) := by
  classical
  refine ⟨h.1,?_⟩
  intro x hx hzero
  change x ∈ insert z S.known at hx
  change Function.update S.data.rank z (S.births+1) x = 0 at hzero
  rcases Finset.mem_insert.mp hx with rfl | hx
  · simp at hzero
  · have hxne : x ≠ z := fun hh => hz (hh ▸ hx)
    exact h.2 x hx (by simpa only [Function.update_of_ne hxne] using hzero)

private def track_read {revDone : List (Event O)} (S : Snapshot A revDone) (o : O)
    (h : A.root (A.ownerCall o) ∨ ∃ p, .enter p ∈ revDone ∧ A.nextCall p = A.ownerCall o) :
    Snapshot A (.read o :: revDone) where
  state := S.state
  owners := S.owners
  agreement := S.agreement
  triangleFree := S.triangleFree
  active := by
    intro c e he hact
    apply S.active c e he
    rcases hact with hr | ⟨p,hp,hc⟩
    · exact Or.inl hr
    · rcases List.mem_cons.mp hp with hh | hh
      · cases hh
      · exact Or.inr ⟨p,hh,hc⟩
  reads := by
    intro p hp
    rw [words_read_cons] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact S.active _ _ (A.pivotIn p) h
    · exact S.reads p hp

private theorem edge_ne_parts {e : Edge} {T : Offer} (he : e ∈ faceEdges T) : e.1 < e.2 := by
  simp [Offer.edges] at he
  rcases he with rfl | rfl | rfl
  · exact T.ab
  · exact T.bc
  · exact T.ab.trans T.bc

private theorem tracked_fresh_step {revDone : List (Event O)} (S : Snapshot A revDone) (o : O)
    (hAct : A.root (A.ownerCall o) ∨ ∃ p, .enter p ∈ revDone ∧ A.nextCall p = A.ownerCall o)
    (hOnce : .enter o ∉ revDone) (hOrigin : Origin seed initial S.state) :
    (∃ N : Snapshot A (.enter o :: revDone), Origin seed initial N.state) ∨
      ∃ G : ExtraAt A revDone o, Origin seed initial G.before.state := by
  let e := A.pivot o
  let a := e.1
  let b := e.2
  have hOrd := S.active _ _ (A.pivotIn o) hAct
  have hKnown := S.state.ordinaryKnown _ hOrd.1
  obtain ⟨haF,hbF⟩ := face_edge_endpoints (A.pivotFace o)
  have hpLt := edge_ne_parts (A.pivotFace o)
  have hab : a ≠ b := hpLt.ne
  have heq : edge a b = e := edge_of_le hpLt.le
  obtain ⟨z,hzF,hza,hzb,hfSet⟩ := third_vertex haF hbF hab
  change z ≠ a at hza
  change z ≠ b at hzb
  have hfEdges := faceEdges_eq_of_three haF hbF hzF hab hza.symm hzb.symm
  have hz : z ∉ S.state.known := by
    intro hFalse
    have hK : faceVerts (A.kind o) ⊆ S.state.known := by
      rw [hfSet]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hKnown.1
      · exact hKnown.2
      · exact hFalse
    have hen := live_face_enabled_of_clean S.agreement S.triangleFree _ (A.live o)
    have hpast := old_face_entry_was_already_entered A.toTapeView S.owners S.agreement o
      hK (A.live o) hen hOrd.2
    exact hOnce ((entered_mem o revDone).mp hpast)
  have hA : edge z a ∈ A.H :=
    A.live o (edge_mem_faceEdges_iff.mpr ⟨hzF,haF,hza⟩)
  have hB : edge z b ∈ A.H :=
    A.live o (edge_mem_faceEdges_iff.mpr ⟨hzF,hbF,hzb⟩)
  let N := enrollFresh S.state z a b hz hKnown.1 hKnown.2 hab
  have hChild : A.focus (A.nextCall o) = freshEdges z a b := by
    rw [A.childFocus, hfEdges]
    change ({edge a b, edge a z, edge b z} : Finset Edge) \ {e} = freshEdges z a b
    rw [← heq]
    change ({edge a b, edge a z, edge b z} : Finset Edge) \ {edge a b} = {edge z a, edge z b}
    rw [edge_comm a z, edge_comm b z]
    have hnea : edge z a ≠ edge a b := by simp [edge_eq_iff,hza,hzb]
    have hneb : edge z b ≠ edge a b := by simp [edge_eq_iff,hza,hzb]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h,hN⟩
      exact h.resolve_left hN
    · intro h
      exact ⟨Or.inr h, h.elim (fun hx => hx.symm ▸ hnea) (fun hx => hx.symm ▸ hneb)⟩
  rcases fresh_visit_dichotomy A.H S.state S.agreement z a b hz hKnown.1 hKnown.2 hab hA hB with hclean | hx
  · have hsub : S.state.data.ordinary ⊆ N.data.ordinary := Finset.subset_union_left
    let B := recordFresh A.toTapeView S.owners o z a b hz hKnown.1 hKnown.2 hab hfSet heq.symm hOrd.2
    refine Or.inl ⟨⟨N,B,hclean,S.triangleFree,?_,?_⟩, origin_fresh hOrigin (hz:=hz) (ha:=hKnown.1) (hb:=hKnown.2) (hab:=hab)⟩
    · intro c f hf hAct'
      have keep (hc : A.root c ∨ ∃ p, .enter p ∈ revDone ∧ A.nextCall p = c) :
          f ∈ N.data.ordinary ∧ B.owner f = c := by
        obtain ⟨ho,how⟩ := S.active c f hf hc
        exact ⟨hsub ho,(refineOwner_preserves_ordinary A.toTapeView S.owners o z a b hz f ho).trans how⟩
      rcases hAct' with hr | ⟨p,hp,hpNext⟩
      · exact keep (Or.inl hr)
      · rcases List.mem_cons.mp hp with hin | hin
        · have heP : p = o := Event.enter.inj hin
          subst p
          rw [← hpNext] at hf ⊢
          rw [hChild] at hf
          refine ⟨Finset.mem_union_right _ hf,?_⟩
          change refineOwner S.owners.owner (A.nextCall o) z a b f = A.nextCall o
          simp [refineOwner,hf]
        · exact keep (Or.inr ⟨p,hin,hpNext⟩)
    · intro p hp
      have ho := S.reads p (by simpa only [words_enter_cons] using hp)
      exact ⟨hsub ho.1,(refineOwner_preserves_ordinary A.toTapeView S.owners o z a b hz
        (A.pivot p) ho.1).trans ho.2⟩
  · obtain ⟨y,hy,hyH,hyNot⟩ := hx
    have hyNE : ¬(y = a ∨ y = b) := fun hh => hyNot
      ((fresh_incidence_iff S.state z a b hz hKnown.1 hKnown.2 hab y hy).mpr hh)
    exact Or.inr ⟨⟨S,z,a,b,y,hz,hKnown.1,hKnown.2,hy,hab,hza,hzb,
      fun hh => hyNE (Or.inl hh),fun hh => hyNE (Or.inr hh),hfSet,heq.symm,hyH⟩,hOrigin⟩

private theorem words_reverse (tr : List (Event O)) : words tr.reverse = (words tr).reverse := by
  induction tr with
  | nil => rfl
  | cons e tr ih =>
    rw [List.reverse_cons,words_append,ih]
    cases e <;> simp

private theorem clean_end {tr : List (Event O)} (S : Snapshot A tr.reverse) :
    NoConflict A.kind (words tr) := by
  have ho : ∀ o ∈ words tr, A.pivot o ∈ S.state.data.ordinary ∧
      S.owners.owner (A.pivot o) = A.ownerCall o := by
    intro o hom
    apply S.reads
    rwa [words_reverse,List.mem_reverse]
  exact retained_reads_no_repeat A.toTapeView S.owners S.agreement
    (fun o _ => A.live o)
    (fun o _ => live_face_enabled_of_clean S.agreement S.triangleFree _ (A.live o))
    (fun o h => (ho o h).1) (fun o h => (ho o h).2)

private theorem tracked_suffix (tr : List (Event O)) (hs : Supported A tr)
    (hUnique : tr.Nodup) (todo revDone : List (Event O))
    (hSplit : tr = revDone.reverse ++ todo) (S : Snapshot A revDone) (hOrigin : Origin seed initial S.state) :
    NoConflict A.kind (words tr) ∨
      ∃ pre o post, tr = pre ++ .enter o :: post ∧
        ∃ G : ExtraAt A pre.reverse o, Origin seed initial G.before.state := by
  induction todo generalizing revDone with
  | nil =>
    have he : tr.reverse = revDone := by simp [hSplit]
    exact Or.inl (clean_end A (he.symm ▸ S))
  | cons e todo ih =>
    have hAct : A.root (A.ownerCall e.address) ∨
        ∃ p, .enter p ∈ revDone ∧ A.nextCall p = A.ownerCall e.address := by
      rcases hs revDone.reverse e todo hSplit with hr | ⟨p,hp,hn⟩
      · exact Or.inl hr
      · exact Or.inr ⟨p,List.mem_reverse.mp hp,hn⟩
    have hAfter : tr = (e :: revDone).reverse ++ todo := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hSplit
    cases e with
    | read o => exact ih _ hAfter (track_read A S o hAct) hOrigin
    | enter o =>
      have he : (revDone.reverse ++ .enter o :: todo).Nodup := hSplit ▸ hUnique
      have hn : .enter o ∉ revDone := by
        intro h
        exact (List.nodup_append.mp he).2.2 _ (List.mem_reverse.mpr h) _
          List.mem_cons_self rfl
      rcases tracked_fresh_step A S o hAct hn hOrigin with h | h
      · obtain ⟨S',hOrigin'⟩ := h
        exact ih _ hAfter S' hOrigin'
      · exact Or.inr ⟨revDone.reverse,o,todo,hSplit,
          by rw [List.reverse_reverse]; exact h⟩

theorem first_tracked_birth_or_no_repeat (tr : List (Event O))
    (hs : Supported A tr) (hUnique : tr.Nodup) (S : Snapshot A []) (hOrigin : Origin seed initial S.state) :
    NoConflict A.kind (words tr) ∨
      ∃ pre o post, tr = pre ++ .enter o :: post ∧
        ∃ G : ExtraAt A pre.reverse o, Origin seed initial G.before.state :=
  tracked_suffix A tr hs hUnique tr [] rfl S hOrigin

/-- The first defect may already lie entirely on seed labels. The
alternative is a real invoked birth, not a merely eager read. -/
theorem first_tracked_defect_or_no_repeat (tr : List (Event O))
    (hs : Supported A tr) (hUnique : tr.Nodup)
    (seed : Finset Edge) (known : Finset Nat)
    (hCanon : ∀ e ∈ seed, e.1 < e.2)
    (hKnown : ∀ e ∈ seed, e.1 ∈ known ∧ e.2 ∈ known)
    (hSeed : seed ⊆ A.H) (hTF : ∀ t : Offer, ¬faceEdges t ⊆ seed)
    (owner : Edge → C) (hRoot : ∀ c, A.root c → ∀ e ∈ A.focus c, e ∈ seed ∧ owner e = c) :
    NoConflict A.kind (words tr) ∨
      (∃ x ∈ known, ∃ y ∈ known, x ≠ y ∧ edge x y ∈ A.H ∧ edge x y ∉ seed) ∨
      ∃ pre o post, tr = pre ++ .enter o :: post ∧
        ∃ G : ExtraAt A pre.reverse o, Origin seed known G.before.state := by
  classical
  let S := initialState seed known hCanon hKnown
  by_cases hAg : HostAgreement A.H S
  · let initialized : Snapshot A [] := {
      state := S
      owners := initialOwners A.toTapeView hCanon hKnown owner
      agreement := hAg
      triangleFree := hTF
      active := by
        intro c e he h
        have hr : A.root c := h.resolve_right (by simp)
        exact hRoot c hr e he
      reads := by simp
    }
    rcases first_tracked_birth_or_no_repeat A tr hs hUnique initialized
      (show Origin seed known initialized.state from ⟨rfl,by
        intro x hx _; exact hx⟩) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · apply Or.inr ∘ Or.inl
    simp only [HostAgreement, S, initialState] at hAg
    push Not at hAg
    obtain ⟨x,hx,y,hy,hxy,hnot⟩ := hAg
    have hback : edge x y ∈ seed → edge x y ∈ A.H := fun h => hSeed h
    exact ⟨x,hx,y,hy,hxy,by tauto, by tauto⟩


section Canonical

open CanonicalDefect RareCover
variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}

/-- The exact canonical first defect, retaining the original seed provenance. -/
theorem canonical_supported_tracked_defect
    (hinit : ∀ T ∈ os, Eligible g T) (roots : Call Root g os L → Prop)
    (tr : List (Event (Address Root g os L))) (h : ∀ e ∈ tr, Legal e.address)
    (hs : RawSupport roots tr) (hn : tr.Nodup)
    (seed : Finset Edge) (known : Finset Nat)
    (hCanon : ∀ e ∈ seed, e.1 < e.2)
    (hKnown : ∀ e ∈ seed, e.1 ∈ known ∧ e.2 ∈ known)
    (hSeed : seed ⊆ g.toFinset) (hTF : ∀ t : Offer, ¬faceEdges t ⊆ seed)
    (owner : Edge → Call Root g os L)
    (hRoot : ∀ c, roots c → ∀ e ∈ (physicalCall c).focus, e ∈ seed ∧ owner e = c) :
    NoConflict (fun o : Address Root g os L => o.2.1) (words tr) ∨
      (∃ x ∈ known, ∃ y ∈ known, x ≠ y ∧ edge x y ∈ g.toFinset ∧ edge x y ∉ seed) ∨
      ∃ (pre : List (Event (Op Root g os L))) (o : Op Root g os L)
        (post : List (Event (Op Root g os L))), tr = pre.map erase ++ .enter o.1 :: post.map erase ∧
        ∃ G : ExtraAt (spec hinit roots) pre.reverse o, Origin seed known G.before.state := by
  have hLiftUnique : (lift tr h).Nodup := List.Nodup.of_map erase (by
    rw [erase_lift]; exact hn)
  rcases first_tracked_defect_or_no_repeat (spec hinit roots) (lift tr h)
    (supported_lift roots tr h hinit hs) hLiftUnique seed known hCanon hKnown hSeed hTF owner hRoot with
    hh | hh | ⟨pre,o,post,hs,hx⟩
  · exact Or.inl ((lift_noRepeat_iff tr h hinit roots).mp hh)
  · exact Or.inr (Or.inl hh)
  · have he := congrArg (List.map erase) hs
    rw [erase_lift,List.map_append,List.map_cons] at he
    exact Or.inr (Or.inr ⟨pre,o,post,he,hx⟩)


/-- Short witness extraction that proves both the actual earlier split
and the provenance of every rank-zero label appearing in that split. -/
theorem short_or_long_tracked_defect (hinit : ∀ T ∈ os, Eligible g T)
    (roots : Call Root g os L → Prop)
    (tr : List (Event (Address Root g os L))) (h : ∀ e ∈ tr, Legal e.address)
    (hs : RawSupport roots tr) (hn : tr.Nodup) (depth : Nat)
    (seed : Finset Edge) (known : Finset Nat)
    (hCanon : ∀ e ∈ seed, e.1 < e.2)
    (hKnown : ∀ e ∈ seed, e.1 ∈ known ∧ e.2 ∈ known)
    (hSeed : seed ⊆ g.toFinset) (hTF : ∀ t : Offer, ¬faceEdges t ⊆ seed)
    (owner : Edge → Call Root g os L)
    (hRoot : ∀ c, roots c → ∀ e ∈ (physicalCall c).focus, e ∈ seed ∧ owner e = c)
    (hb : ¬NoConflict (fun o : Address Root g os L => o.2.1) (words tr)) :
    (∃ o : Address Root g os L, .enter o ∈ tr ∧ depth ≤ o.1.history.back.length+1) ∨
    (∃ x ∈ known, ∃ y ∈ known, x ≠ y ∧ edge x y ∈ g.toFinset ∧ edge x y ∉ seed) ∨
    ∃ (pre : List (Event (Op Root g os L))) (o : Op Root g os L)
      (post : List (Event (Op Root g os L))),
      stopBefore (longAt depth) tr = pre.map erase ++ .enter o.1 :: post.map erase ∧
      o.1.1.history.back.length + 1 < depth ∧
      ∃ G : ExtraAt (spec hinit roots) pre.reverse o, Origin seed known G.before.state := by
  classical
  let small := stopBefore (longAt depth) tr
  have hPrefix : small <+: tr := stopBefore_prefix _ _
  have hSmall : ∀ e ∈ small, Legal e.address := fun e he => h e (hPrefix.sublist.subset he)
  rcases canonical_supported_tracked_defect hinit roots small hSmall
    (rawSupport_prefix hs hPrefix) (hPrefix.sublist.nodup hn)
    seed known hCanon hKnown hSeed hTF owner hRoot with hNo | hInit | ⟨pre,o,post,he,hx⟩
  · left
    by_contra! hNoLong
    have hCut : small = tr := stopBefore_eq_of_no_target _ _ (by
      intro e he
      cases e with
      | read _ => rfl
      | enter q => simp [longAt,not_le.mpr (hNoLong q he)])
    rw [hCut] at hNo
    exact hb hNo
  · exact Or.inr (Or.inl hInit)
  · right
    right
    have ho : .enter o.1 ∈ small := by rw [he]; simp
    have hSafe : longAt depth (.enter o.1) = false := stopBefore_safe _ _ _ ho
    have hShort : o.1.1.history.back.length + 1 < depth := by simpa [longAt] using hSafe
    exact ⟨pre,o,post,he,hShort,hx⟩


end Canonical

end
end JSP960.BookSingleSurvival.SeedOrigin

