module

public import BookSingleSurvivalBirthLedger
public import BookJointSurvivalRepeatGeometry
@[expose] public section

/-!
# Resource ownership rules out old births during a clean replay

The owner of an ordinary edge is a logical call, not a physical identity.
Every registered positive-rank birth remembers its original occurrence
and the owners of its two fresh resources. Parent omission then rules
out the only apparent return to an old birth face. Pure triangle geometry
comes from the joint formalization.
-/
namespace JSP960.BookSingleSurvival.OwnerLedger

open TerminalInvariants RemovalProcess BirthLedger
open JSP960.BookJointSurvival
universe u v
noncomputable section

variable {O : Type u} {C : Type v}

/-- The four maps needed from a canonical occurrence presentation. -/
structure TapeView (O : Type u) (C : Type v) where
  kind : O → Offer
  ownerCall : O → C
  nextCall : O → C
  pivot : O → Edge
  pivotFace : ∀ o, pivot o ∈ faceEdges (kind o)
  uniq : ∀ o p, ownerCall o = ownerCall p → kind o = kind p → o = p
  omitsParent : ∀ o p, nextCall o = ownerCall p → kind o ≠ kind p

/-- For each actually enrolled birth, keep the actual entering address and
the incidence owners. In particular the two backwards resources are not
reassigned to the original parent call. -/
structure RecordedBirth (A : TapeView O C) (owner : Edge → C)
    (S : CleanState) (past : List O) (z : Nat) where
  occ : O
  occPast : occ ∈ past
  a : Nat
  b : Nat
  aOld : a ∈ S.known
  bOld : b ∈ S.known
  ab : a ≠ b
  az : a ≠ z
  bz : b ≠ z
  parents : S.data.parents z = {a,b}
  vertices : faceVerts (A.kind occ) = {a,b,z}
  pivot : A.pivot occ = edge a b
  backA : owner (edge z a) = A.nextCall occ
  backB : owner (edge z b) = A.nextCall occ
  prior : owner (edge a b) = A.ownerCall occ

/-- It suffices to assign owners to ordinary resources, and record
births only for positive-rank labels. -/
structure Owners (A : TapeView O C) (S : CleanState) (past : List O) where
  owner : Edge → C
  rankKnown : ∀ z, 0 < S.data.rank z → z ∈ S.known
  birth : ∀ z, 0 < S.data.rank z → RecordedBirth A owner S past z

variable (A : TapeView O C)

theorem birth_owner_avoids_latest {S : CleanState} {past : List O}
    (B : Owners A S past) (o : O) (z : Nat) (hR : 0 < S.data.rank z)
    (hV : faceVerts (A.kind o) = insert z (S.data.parents z))
    (hOwn : B.owner (A.pivot o) = A.ownerCall o) :
    (A.pivot o).1 ≠ z ∧ (A.pivot o).2 ≠ z := by
  let b := B.birth z hR
  have hSet : faceVerts (A.kind o) = faceVerts (A.kind b.occ) := by
    rw [hV, b.parents, b.vertices]
    ext x
    simp
    tauto
  have hKind := offer_eq_of_verts_eq hSet
  have ha : b.a ∈ faceVerts (A.kind b.occ) := by rw [b.vertices]; simp
  have hb : b.b ∈ faceVerts (A.kind b.occ) := by rw [b.vertices]; simp
  have hz : z ∈ faceVerts (A.kind b.occ) := by rw [b.vertices]; simp
  have hE := faceEdges_eq_of_three ha hb hz b.ab b.az b.bz
  have hp := A.pivotFace o
  rw [hKind,hE] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · rw [hp]
    rcases le_total b.a b.b with hl | hl
    · simpa only [edge_of_le hl] using And.intro b.az b.bz
    · simpa only [edge_comm b.a b.b, edge_of_le hl] using And.intro b.bz b.az
  · rw [hp, edge_comm b.a z, b.backA] at hOwn
    exact (A.omitsParent b.occ o hOwn hKind.symm).elim
  · rw [hp, edge_comm b.b z, b.backB] at hOwn
    exact (A.omitsParent b.occ o hOwn hKind.symm).elim

/-- Under a clean host agreement a genuinely new visit cannot have a
known third label. If it did, it would be a previously visited birth
face, read by exactly its original call. -/
theorem old_face_entry_was_already_entered {H : Finset Edge} {S : CleanState}
    {past : List O} (B : Owners A S past) (hS : HostAgreement H S)
    (o : O) (hKnown : faceVerts (A.kind o) ⊆ S.known)
    (hIn : faceEdges (A.kind o) ⊆ H) (hEnabled : enabled S.data.seed (A.kind o) = true)
    (hOwn : B.owner (A.pivot o) = A.ownerCall o) : o ∈ past := by
  classical
  have hOrd : faceEdges (A.kind o) ⊆ S.data.ordinary ∪ S.data.extra := by
    intro e he
    obtain ⟨h1,h2⟩ := face_edge_endpoints he
    have hlt : e.1 < e.2 := by
      simp [Offer.edges] at he
      rcases he with rfl | rfl | rfl
      · exact (A.kind o).ab
      · exact (A.kind o).bc
      · exact (A.kind o).ab.trans (A.kind o).bc
    have hEq : edge e.1 e.2 = e := edge_of_le hlt.le
    exact Finset.mem_union_left _ (hEq ▸ (hS e.1 (hKnown h1) e.2 (hKnown h2) hlt.ne).mp
      (hEq.symm ▸ hIn he))
  have hBirth : S.data.birthFace (A.kind o) := by
    by_contra hn
    obtain ⟨e,_,he⟩ := exceptional_has_extra ⟨hOrd,hEnabled⟩ hn
    rw [S.extraEmpty] at he
    exact Finset.notMem_empty e he
  obtain ⟨z,hz,hR,hV⟩ := hBirth
  let b := B.birth z hR
  have hKind : A.kind o = A.kind b.occ := by
    apply offer_eq_of_verts_eq
    rw [hV, b.parents, b.vertices]
    ext x
    simp
    tauto
  have hFace : A.pivot b.occ ∈ faceEdges (A.kind o) := hKind.symm ▸ A.pivotFace b.occ
  have hAvoid := birth_owner_avoids_latest A B o z hR hV hOwn
  have hAvoidOld : (A.pivot b.occ).1 ≠ z ∧ (A.pivot b.occ).2 ≠ z := by
    rw [b.pivot]
    rcases le_total b.a b.b with hl | hl
    · simpa only [edge_of_le hl] using And.intro b.az b.bz
    · simpa only [edge_comm b.a b.b, edge_of_le hl] using And.intro b.bz b.az
  have hPiv := birth_pivot_unique hz (A.pivotFace o) hFace hAvoid.1 hAvoid.2 hAvoidOld.1 hAvoidOld.2
  have hc : A.ownerCall o = A.ownerCall b.occ := by
    rw [← hOwn, hPiv, b.pivot, b.prior]
  rw [A.uniq o b.occ hc hKind]
  exact b.occPast

/-- As long as the clean ledger persists, two genuinely distinct
eager read addresses have different real triangle types. -/
theorem retained_reads_no_repeat {H : Finset Edge} {S : CleanState}
    {past log : List O} (B : Owners A S past) (hS : HostAgreement H S)
    (hLive : ∀ o ∈ log, faceEdges (A.kind o) ⊆ H)
    (hEnabled : ∀ o ∈ log, enabled S.data.seed (A.kind o) = true)
    (hOrd : ∀ o ∈ log, A.pivot o ∈ S.data.ordinary)
    (hOwn : ∀ o ∈ log, B.owner (A.pivot o) = A.ownerCall o) :
    NoConflict A.kind log := by
  classical
  intro o ho p hp hKind
  by_cases hPiv : A.pivot o = A.pivot p
  · exact A.uniq o p ((hOwn o ho).symm.trans (hPiv ▸ hOwn p hp)) hKind
  have hA := S.ordinaryKnown _ (hOrd o ho)
  have hB := S.ordinaryKnown _ (hOrd p hp)
  have hK := two_focus_resources_enroll_face (A.pivotFace o)
    (hKind.symm ▸ A.pivotFace p) hPiv hA.1 hA.2 hB.1 hB.2
  obtain ⟨z,hz,hR,hV⟩ : S.data.birthFace (A.kind o) := by
    have hSub : faceEdges (A.kind o) ⊆ S.data.ordinary ∪ S.data.extra := by
      intro e he
      obtain ⟨h1,h2⟩ := face_edge_endpoints he
      have hlt : e.1 < e.2 := by
        simp [Offer.edges] at he
        rcases he with rfl | rfl | rfl
        · exact (A.kind o).ab
        · exact (A.kind o).bc
        · exact (A.kind o).ab.trans (A.kind o).bc
      have hEq : edge e.1 e.2 = e := edge_of_le hlt.le
      exact Finset.mem_union_left _ (hEq ▸ (hS e.1 (hK h1) e.2 (hK h2) hlt.ne).mp
        (hEq.symm ▸ hLive o ho he))
    by_contra hn
    obtain ⟨e,_,he⟩ := exceptional_has_extra ⟨hSub,hEnabled o ho⟩ hn
    rw [S.extraEmpty] at he
    exact Finset.notMem_empty e he
  have h1 := birth_owner_avoids_latest A B o z hR hV (hOwn o ho)
  have h2 := birth_owner_avoids_latest A B p z hR (hKind ▸ hV) (hOwn p hp)
  exact (hPiv (birth_pivot_unique hz (A.pivotFace o) (hKind.symm ▸ A.pivotFace p)
    h1.1 h1.2 h2.1 h2.2)).elim

/-- Seed each chosen watched edge with the corresponding logical root
owner. Extra host edges on these labels are checked separately. -/
def initialState (seed : Finset Edge) (known : Finset Nat)
    (hCanon : ∀ e ∈ seed, e.1 < e.2)
    (hKnown : ∀ e ∈ seed, e.1 ∈ known ∧ e.2 ∈ known) : CleanState where
  data := {
    seed := seed
    ordinary := seed
    extra := ∅
    rank := fun _ => 0
    parents := fun _ => ∅
    seedOrdinary := fun _ h => h
    disjoint := by simp
    seedInitial := by simp
    ordinaryCanonical := hCanon
    ordinaryShape := fun _ _ h => Or.inl h
    uniqueRank := by simp
    parentBound := by simp
  }
  known := known
  births := 0
  rankBound := by simp
  ordinaryKnown := hKnown
  extraEmpty := rfl

def initialOwners {seed : Finset Edge} {known : Finset Nat}
    (hCanon : ∀ e ∈ seed, e.1 < e.2)
    (hKnown : ∀ e ∈ seed, e.1 ∈ known ∧ e.2 ∈ known)
    (owner : Edge → C) : Owners A (initialState seed known hCanon hKnown) [] where
  owner := owner
  rankKnown := by simp [initialState]
  birth := by
    intro z hz
    exact (Nat.lt_irrefl 0 hz).elim

/-- Ownership changes only on the two newly registered resources. -/
def refineOwner (old : Edge → C) (new : C) (z a b : Nat) (e : Edge) : C :=
  if e ∈ freshEdges z a b then new else old e

theorem refineOwner_preserves_ordinary {S : CleanState} {past : List O}
    (B : Owners A S past) (o : O) (z a b : Nat) (hz : z ∉ S.known)
    (e : Edge) (he : e ∈ S.data.ordinary) :
    refineOwner B.owner (A.nextCall o) z a b e = B.owner e := by
  have hno : e ∉ freshEdges z a b := by
    intro hf
    have heK := S.ordinaryKnown e he
    simp [freshEdges] at hf
    rcases hf with rfl | rfl
    · rcases le_total z a with hl | hl
      · rw [edge_of_le hl] at heK
        exact hz heK.1
      · rw [edge_comm z a, edge_of_le hl] at heK
        exact hz heK.2
    · rcases le_total z b with hl | hl
      · rw [edge_of_le hl] at heK
        exact hz heK.1
      · rw [edge_comm z b, edge_of_le hl] at heK
        exact hz heK.2
  simp [refineOwner,hno]

/-- Synchronize the actual birth entry and the ordinary resource
enrollment. Earlier origins and the ownership of their resources are
unchanged. -/
def recordFresh {S : CleanState} {past : List O}
    (B : Owners A S past) (o : O) (z a b : Nat)
    (hz : z ∉ S.known) (ha : a ∈ S.known) (hb : b ∈ S.known) (hab : a ≠ b)
    (hVerts : faceVerts (A.kind o) = {a,b,z}) (hP : A.pivot o = edge a b)
    (hOw : B.owner (A.pivot o) = A.ownerCall o) :
    Owners A (enrollFresh S z a b hz ha hb hab) (o :: past) := by
  let S' := enrollFresh S z a b hz ha hb hab
  let U := refineOwner B.owner (A.nextCall o) z a b
  have hUpRank (w : Nat) (hw : w ≠ z) : S'.data.rank w = S.data.rank w :=
    Function.update_of_ne hw _ _
  have hUpPar (w : Nat) (hw : w ≠ z) : S'.data.parents w = S.data.parents w :=
    Function.update_of_ne hw _ _
  have hin (w : Nat) (hw : w ∈ S.known) : w ∈ S'.known := Finset.mem_insert_of_mem hw
  have haz : a ≠ z := fun hh => hz (hh ▸ ha)
  have hbz : b ≠ z := fun hh => hz (hh ▸ hb)
  have hu (x y : Nat) (hx : x ≠ z) (hy : y ≠ z) : U (edge x y) = B.owner (edge x y) := by
    simp [U, refineOwner, freshEdges, edge_eq_iff,hx,hy]
  refine ⟨U, ?_, ?_⟩
  · intro w hw
    change 0 < S'.data.rank w at hw
    by_cases he : w = z
    · subst w
      exact Finset.mem_insert_self _ _
    · exact hin w (B.rankKnown w (by simpa only [hUpRank w he] using hw))
  · intro w hw
    change 0 < S'.data.rank w at hw
    by_cases he : w = z
    · subst w
      exact {
        occ := o
        occPast := List.mem_cons_self
        a := a
        b := b
        aOld := hin a ha
        bOld := hin b hb
        ab := hab
        az := haz
        bz := hbz
        parents := Function.update_self _ _ _
        vertices := hVerts
        pivot := hP
        backA := by simp [U, refineOwner, freshEdges]
        backB := by simp [U, refineOwner, freshEdges]
        prior := (hu a b haz hbz).trans (hP ▸ hOw)
      }
    · have hr : 0 < S.data.rank w := by simpa only [hUpRank w he] using hw
      let old := B.birth w hr
      have hao : old.a ≠ z := fun h => hz (h ▸ old.aOld)
      have hbo : old.b ≠ z := fun h => hz (h ▸ old.bOld)
      exact {
        occ := old.occ
        occPast := List.mem_cons_of_mem _ old.occPast
        a := old.a
        b := old.b
        aOld := hin old.a old.aOld
        bOld := hin old.b old.bOld
        ab := old.ab
        az := old.az
        bz := old.bz
        parents := (hUpPar w he).trans old.parents
        vertices := old.vertices
        pivot := old.pivot
        backA := (hu w old.a he hao).trans old.backA
        backB := (hu w old.b he hbo).trans old.backB
        prior := (hu old.a old.b hao hbo).trans old.prior
      }

/-- An ordinary seed may be viewed as a triangle exclusion without
physically deleting any candidate from the real tape. The condition is
used only during a clean prefix. -/
def TriangleFreeSeed (S : CleanState) : Prop :=
  ∀ T : Offer, ¬faceEdges T ⊆ S.data.seed

theorem live_face_enabled_of_clean {H : Finset Edge} {S : CleanState}
    (hS : HostAgreement H S) (hTF : TriangleFreeSeed S) (T : Offer)
    (hLive : faceEdges T ⊆ H) : enabled S.data.seed T = true := by
  classical
  unfold enabled
  apply decide_eq_true
  by_contra! hGe
  obtain ⟨e, he, f, hf, hnef⟩ := Finset.one_lt_card.mp (show 1 < (faceEdges T ∩ S.data.seed).card by omega)
  let K := S.known.filter (fun v => S.data.rank v = 0)
  have hzero (e : Edge) (he : e ∈ S.data.seed) : e.1 ∈ K ∧ e.2 ∈ K := by
    have hK := S.ordinaryKnown e (S.data.seedOrdinary he)
    have hR := S.data.seedInitial e he
    exact ⟨Finset.mem_filter.mpr ⟨hK.1,hR.1⟩,Finset.mem_filter.mpr ⟨hK.2,hR.2⟩⟩
  obtain ⟨heT,heS⟩ := Finset.mem_inter.mp he
  obtain ⟨hfT,hfS⟩ := Finset.mem_inter.mp hf
  have hVert := two_focus_resources_enroll_face heT hfT hnef
    (hzero e heS).1 (hzero e heS).2 (hzero f hfS).1 (hzero f hfS).2
  apply hTF T
  intro g hg
  have hK := face_edge_endpoints hg
  obtain ⟨h1K,h1R⟩ := Finset.mem_filter.mp (hVert hK.1)
  obtain ⟨h2K,h2R⟩ := Finset.mem_filter.mp (hVert hK.2)
  have hlt : g.1 < g.2 := by
    simp [Offer.edges] at hg
    rcases hg with rfl | rfl | rfl
    · exact T.ab
    · exact T.bc
    · exact T.ab.trans T.bc
  have hgE : edge g.1 g.2 = g := edge_of_le hlt.le
  have hO := (hS g.1 h1K g.2 h2K hlt.ne).mp (hgE.symm ▸ hLive hg)
  rw [← hgE]
  rcases S.data.ordinaryShape _ _ hO with hs | hs | hs
  · exact hs
  · omega
  · omega

end
end JSP960.BookSingleSurvival.OwnerLedger
