module

public import BookSingleSurvivalShortRoster
@[expose] public section

/-! The degree scanner is allowed to stop at the first extra host edge,
which also prevents a future repeated eager read. Retain the clean
actual snapshot on the other branch, rather than replacing it by a bare
"no repeated priorities" Boolean. This lets the old-label argument use
the same certified birth identities. -/
namespace JSP960.TerminalDegreeAdaptive
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookSingleSurvival
open Catalog Eager Visits BirthLedger OwnerLedger Chronological SeedOrigin CanonicalDefect TapeSupport VisitUnique
open scoped List
noncomputable section
variable {O C : Type*} (A : Spec O C) {seed : Finset Edge} {initial : Finset ℕ}

private def degree_track_read {revDone : List (Event O)} (S : Snapshot A revDone) (o : O)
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

private theorem degree_edge_ne_parts {e : Edge} {T : Offer} (he : e ∈ faceEdges T) : e.1 < e.2 := by
  simp [Offer.edges] at he
  rcases he with rfl | rfl | rfl
  · exact T.ab
  · exact T.bc
  · exact T.ab.trans T.bc

private theorem degree_tracked_fresh_step {revDone : List (Event O)} (S : Snapshot A revDone) (o : O)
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
  have hpLt := degree_edge_ne_parts (A.pivotFace o)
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

theorem degree_tracked_suffix (tr : List (Event O)) (hs : Supported A tr)
    (hUnique : tr.Nodup) (todo revDone : List (Event O))
    (hSplit : tr=revDone.reverse++todo) (S : Snapshot A revDone)
    (hOrigin : Origin seed initial S.state) :
    (∃ T : Snapshot A tr.reverse,Origin seed initial T.state) ∨
      ∃ pre o post,tr=pre++ .enter o::post ∧
        ∃ G : ExtraAt A pre.reverse o,Origin seed initial G.before.state := by
  induction todo generalizing revDone with
  | nil =>
    have he : tr.reverse=revDone := by simp [hSplit]
    subst revDone
    exact Or.inl ⟨S,hOrigin⟩
  | cons e todo ih =>
    have hAct : A.root (A.ownerCall e.address) ∨
        ∃ p, .enter p∈revDone ∧ A.nextCall p=A.ownerCall e.address := by
      rcases hs revDone.reverse e todo hSplit with hr|⟨p,hp,hn⟩
      · exact Or.inl hr
      · exact Or.inr ⟨p,List.mem_reverse.mp hp,hn⟩
    have hAfter : tr=(e::revDone).reverse++todo := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hSplit
    cases e with
    | read o => exact ih _ hAfter (degree_track_read A S o hAct) hOrigin
    | enter o =>
      have he : (revDone.reverse++ .enter o::todo).Nodup:=hSplit ▸ hUnique
      have hn : .enter o∉revDone := by
        intro h
        exact (List.nodup_append.mp he).2.2 _ (List.mem_reverse.mpr h) _
          List.mem_cons_self rfl
      rcases degree_tracked_fresh_step A S o hAct hn hOrigin with h|h
      · obtain ⟨S',hOrigin'⟩:=h
        exact ih _ hAfter S' hOrigin'
      · exact Or.inr ⟨revDone.reverse,o,todo,hSplit,by rw [List.reverse_reverse]; exact h⟩

theorem degree_initial_single_edge_agrees
    (u x : ℕ) (hE : edge u x∈A.H) :
    ∀ (hc : ∀ e∈({edge u x}:Finset Edge),e.1<e.2)
      (hk : ∀ e∈({edge u x}:Finset Edge),e.1∈({u,x}:Finset ℕ) ∧ e.2∈({u,x}:Finset ℕ)),
      HostAgreement A.H (initialState {edge u x} {u,x} hc hk) := by
  classical
  intro hc hk
  unfold HostAgreement
  simp only [initialState,Finset.mem_insert,Finset.mem_singleton]
  intro a ha b hb hab
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (hab rfl).elim
  · simp [hE]
  · rw [edge_comm a b]; simp [hE]
  · exact (hab rfl).elim

theorem degree_single_edge_actual_clean_or_extra
    {R V : Type*} [LinearOrder V] {g : Graph} {os : List Offer} {L : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (c : Call R g os L)
    (u x : ℕ) (hne : u≠x) (he : edge u x∈g.toFinset)
    (hRoot : (physicalCall c).parent=none)
    (hFocus : (physicalCall c).focus={edge u x})
    (fuel : ℕ) (t : V) (get : Address R g os L→V)
    (hcap : fuel+c.history.back.length≤L+1) :
    let A := spec hinit (·=c)
    let tr := (canonicalVisits c fuel t get).1
    let legal := event_catalog_regular hinit c (Or.inl ⟨hRoot,by simp [hFocus]⟩) fuel t get
    (∃ S : Snapshot A (lift tr legal).reverse,Origin {edge u x} {u,x} S.state) ∨
      ∃ (pre : List (Event (Op R g os L))) (o : Op R g os L) (post : List (Event (Op R g os L))),
        tr=pre.map erase++ .enter o.1::post.map erase ∧
        ∃ E : ExtraAt A pre.reverse o,Origin {edge u x} {u,x} E.before.state := by
  classical
  dsimp only
  let A := spec hinit (·=c)
  let tr := (canonicalVisits c fuel t get).1
  have hr : SeedAndAncestors.Regular (physicalCall c) := Or.inl ⟨hRoot,by simp [hFocus]⟩
  let legal := event_catalog_regular hinit c hr fuel t get
  let seed : Finset Edge := {edge u x}
  let known : Finset ℕ := {u,x}
  have hc (e : Edge) (hh : e∈seed) : e.1<e.2 := by
    have H : e=edge u x := by simpa [seed] using hh
    rw [H]
    rcases lt_or_gt_of_ne hne with hh|hh
    · simpa [edge_of_le hh.le] using hh
    · rw [edge_comm u x]
      simpa [edge_of_le hh.le] using hh
  have hk (e : Edge) (hh : e∈seed) : e.1∈known ∧ e.2∈known := by
    have H : e=edge u x := by simpa [seed] using hh
    rw [H]
    rcases le_total u x with hl|hr
    · simp [known,edge_of_le hl]
    · rw [edge_comm u x]
      simp [known,edge_of_le hr]
  let S := initialState seed known hc hk
  have hAg : HostAgreement A.H S :=
    degree_initial_single_edge_agrees A u x he hc hk
  let T : Snapshot A [] := {
    state := S
    owners := initialOwners A.toTapeView hc hk (fun _=>c)
    agreement := hAg
    triangleFree := by
      intro t he
      have hl := Finset.card_le_card he
      rw [faceEdges_card] at hl
      change 3≤seed.card at hl
      simp [seed] at hl
    active := by
      intro d e hE H
      have hD : d=c := H.resolve_right (by simp)
      subst d
      change e∈(physicalCall c).focus at hE
      rw [hFocus] at hE
      exact ⟨hE,rfl⟩
    reads := by simp
  }
  have hInit : Origin seed known T.state := ⟨rfl,by
    intro x hx _
    exact hx⟩
  have hs : RawSupport (·=c) tr :=
    fun _ _ _ h=>(single_replay_admits_actual_prefix hinit c hr fuel t get hcap h).2
  have hErase : (lift tr legal).map erase = tr := erase_lift tr legal
  have hN : (lift tr legal).Nodup := List.Nodup.of_map erase (by
    rw [hErase]; exact canonicalVisits_nodup c fuel t get hcap)
  rcases degree_tracked_suffix A (lift tr legal)
    (supported_lift (·=c) tr legal hinit hs) hN (lift tr legal) [] rfl T hInit with H|H
  · exact Or.inl H
  · obtain ⟨pre,o,post,hh,E,hE⟩:=H
    have hh' := congrArg (List.map erase) hh
    rw [hErase,List.map_append,List.map_cons] at hh'
    exact Or.inr ⟨pre,o,post,hh',E,hE⟩

#print axioms degree_single_edge_actual_clean_or_extra
end
end JSP960.TerminalDegreeAdaptive
