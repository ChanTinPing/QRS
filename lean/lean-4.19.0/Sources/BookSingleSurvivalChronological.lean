module

public import BookSingleSurvivalTapeSupport
@[expose] public section

/-!
# Chronological defect extraction for an occurrence tape

Starting at a clean seed and exposed roots, every read preserves the
ledger; every new entry either births a fresh label or exposes one
extra old-neighbor resource. Consequently an actual raw-address repeat
can first be charged to an initial defect or a birth defect. A depth
cutoff, if used, is external to the label ledger.
-/
namespace JSP960.BookSingleSurvival.Chronological

open TerminalInvariants RemovalProcess Catalog Eager Visits BirthLedger OwnerLedger
open JSP960.BookJointSurvival
open scoped List
universe u v
noncomputable section

variable {O : Type u} {C : Type v}

/-- The focus boundary and physical host for an occurrence presentation. -/
structure Spec (O : Type u) (C : Type v) extends TapeView O C where
  H : Finset Edge
  focus : C → Finset Edge
  root : C → Prop
  pivotIn : ∀ o, pivot o ∈ focus (ownerCall o)
  childFocus : ∀ o, focus (nextCall o) = faceEdges (kind o) \ {pivot o}
  live : ∀ o, faceEdges (kind o) ⊆ H

def entered : List (Event O) → List O
  | [] => []
  | .enter o :: es => o :: entered es
  | .read _ :: es => entered es

theorem entered_mem (o : O) (es : List (Event O)) :
    o ∈ entered es ↔ .enter o ∈ es := by
  induction es with
  | nil => simp [entered]
  | cons e es ih =>
    cases e <;> simp [entered, ih]

variable (A : Spec O C)

/-- All events are supported by a starting root or by an actual earlier
entry; the split must be chronological. -/
def Supported (tr : List (Event O)) : Prop :=
  ∀ pre e post, tr = pre ++ e :: post → A.root (A.ownerCall e.address) ∨
    ∃ q, .enter q ∈ pre ∧ A.nextCall q = A.ownerCall e.address

/-- The consumed event list is stored reversed. Every ordinary resource
once registered has the same owner for all later reads. -/
structure Snapshot (revDone : List (Event O)) where
  state : CleanState
  owners : Owners A.toTapeView state (entered revDone)
  agreement : HostAgreement A.H state
  triangleFree : TriangleFreeSeed state
  active : ∀ c e, e ∈ A.focus c →
    (A.root c ∨ ∃ o, .enter o ∈ revDone ∧ A.nextCall o = c) →
    e ∈ state.data.ordinary ∧ owners.owner e = c
  reads : ∀ o ∈ words revDone, A.pivot o ∈ state.data.ordinary ∧
    owners.owner (A.pivot o) = A.ownerCall o


private def clean_read {revDone : List (Event O)} (S : Snapshot A revDone) (o : O)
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

/-- The certificate stops immediately before a *real logical enter*.
Its endpoints respectively are the newly introduced label and an older
non-parent label. All prior births and raw reads are in the snapshot. -/
structure ExtraAt (revDone : List (Event O)) (o : O) where
  before : Snapshot A revDone
  z : Nat
  a : Nat
  b : Nat
  y : Nat
  zNew : z ∉ before.state.known
  aOld : a ∈ before.state.known
  bOld : b ∈ before.state.known
  yOld : y ∈ before.state.known
  ab : a ≠ b
  za : z ≠ a
  zb : z ≠ b
  ya : y ≠ a
  yb : y ≠ b
  vertices : faceVerts (A.kind o) = {a,b,z}
  pivot : A.pivot o = edge a b
  extra : edge z y ∈ A.H

private theorem edge_ne_parts {e : Edge} {T : Offer} (he : e ∈ faceEdges T) : e.1 < e.2 := by
  simp [Offer.edges] at he
  rcases he with rfl | rfl | rfl
  · exact T.ab
  · exact T.bc
  · exact T.ab.trans T.bc

theorem fresh_step {revDone : List (Event O)} (S : Snapshot A revDone) (o : O)
    (hAct : A.root (A.ownerCall o) ∨ ∃ p, .enter p ∈ revDone ∧ A.nextCall p = A.ownerCall o)
    (hOnce : .enter o ∉ revDone) :
    Nonempty (Snapshot A (.enter o :: revDone)) ∨ Nonempty (ExtraAt A revDone o) := by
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
    refine Or.inl ⟨⟨N,B,hclean,S.triangleFree,?_,?_⟩⟩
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
      fun hh => hyNE (Or.inl hh),fun hh => hyNE (Or.inr hh),hfSet,heq.symm,hyH⟩⟩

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

private theorem replay_suffix (tr : List (Event O)) (hs : Supported A tr)
    (hUnique : tr.Nodup) (todo revDone : List (Event O))
    (hSplit : tr = revDone.reverse ++ todo) (S : Snapshot A revDone) :
    NoConflict A.kind (words tr) ∨
      ∃ pre o post, tr = pre ++ .enter o :: post ∧ Nonempty (ExtraAt A pre.reverse o) := by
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
    | read o => exact ih _ hAfter (clean_read A S o hAct)
    | enter o =>
      have he : (revDone.reverse ++ .enter o :: todo).Nodup := hSplit ▸ hUnique
      have hn : .enter o ∉ revDone := by
        intro h
        exact (List.nodup_append.mp he).2.2 _ (List.mem_reverse.mpr h) _
          List.mem_cons_self rfl
      rcases fresh_step A S o hAct hn with h | h
      · obtain ⟨S'⟩ := h
        exact ih _ hAfter S'
      · exact Or.inr ⟨revDone.reverse,o,todo,hSplit,
          by simpa only [List.reverse_reverse] using h⟩

theorem first_birth_defect_or_no_repeat (tr : List (Event O))
    (hs : Supported A tr) (hUnique : tr.Nodup) (S : Snapshot A []) :
    NoConflict A.kind (words tr) ∨
      ∃ pre o post, tr = pre ++ .enter o :: post ∧ Nonempty (ExtraAt A pre.reverse o) :=
  replay_suffix A tr hs hUnique tr [] rfl S

/-- The first defect may already lie entirely on seed labels. The
alternative is a real invoked birth, not a merely eager read. -/
theorem first_defect_or_no_repeat (tr : List (Event O))
    (hs : Supported A tr) (hUnique : tr.Nodup)
    (seed : Finset Edge) (known : Finset Nat)
    (hCanon : ∀ e ∈ seed, e.1 < e.2)
    (hKnown : ∀ e ∈ seed, e.1 ∈ known ∧ e.2 ∈ known)
    (hSeed : seed ⊆ A.H) (hTF : ∀ t : Offer, ¬faceEdges t ⊆ seed)
    (owner : Edge → C) (hRoot : ∀ c, A.root c → ∀ e ∈ A.focus c, e ∈ seed ∧ owner e = c) :
    NoConflict A.kind (words tr) ∨
      (∃ x ∈ known, ∃ y ∈ known, x ≠ y ∧ edge x y ∈ A.H ∧ edge x y ∉ seed) ∨
      ∃ pre o post, tr = pre ++ .enter o :: post ∧ Nonempty (ExtraAt A pre.reverse o) := by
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
    rcases first_birth_defect_or_no_repeat A tr hs hUnique initialized with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · apply Or.inr ∘ Or.inl
    simp only [HostAgreement, S, initialState] at hAg
    push Not at hAg
    obtain ⟨x,hx,y,hy,hxy,hnot⟩ := hAg
    have hback : edge x y ∈ seed → edge x y ∈ A.H := fun h => hSeed h
    exact ⟨x,hx,y,hy,hxy,by tauto, by tauto⟩

end
end JSP960.BookSingleSurvival.Chronological
