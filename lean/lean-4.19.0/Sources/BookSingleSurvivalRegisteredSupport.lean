module

public import BookSingleSurvivalRareCover
public import BookJointSurvivalBirths
@[expose] public section

/-!
# Recover distinct labelled births from the clean actual prefix

All earlier selected entries can be registered without adding a new
invariant to the chronological scanner. Their child resources are
already owned in the clean snapshot, so all three labels are known;
their actual earlier raw read identifies the unique ordinary birth.
-/
namespace JSP960.BookSingleSurvival.RegisteredSupport
open TerminalInvariants RemovalProcess Catalog Eager Visits TapeSupport
open BirthLedger OwnerLedger Chronological CanonicalDefect
open JSP960.BookJointSurvival
open scoped List
universe u v
noncomputable section

variable {O : Type u} {C : Type v} (A : Spec O C)

private theorem face_order (T : Offer) (e : Edge) (he : e ∈ faceEdges T) : e.1 < e.2 := by
  simp [Offer.edges] at he
  rcases he with rfl | rfl | rfl
  · exact T.ab
  · exact T.bc
  · exact T.ab.trans T.bc

private theorem ordinary_of_clean_face {rev : List (Event O)} (S : Snapshot A rev) (o : O)
    (hKnown : faceVerts (A.kind o) ⊆ S.state.known) :
    faceEdges (A.kind o) ⊆ S.state.data.ordinary := by
  intro e he
  have hlt := face_order _ _ he
  obtain ⟨h1,h2⟩ := face_edge_endpoints he
  have h := (S.agreement e.1 (hKnown h1) e.2 (hKnown h2) hlt.ne).mp
    (by rw [edge_of_le hlt.le]; exact A.live o he)
  rwa [edge_of_le hlt.le] at h

private theorem latest_parent_from_ordinary {S : CleanState} {x y : Nat}
    (h : edge x y ∈ S.data.ordinary) (hr : S.data.rank x < S.data.rank y) :
    x ∈ S.data.parents y := by
  rcases S.data.ordinaryShape x y h with h | h | h
  · have hzero := S.data.seedInitial _ h
    rcases le_total x y with hl | hl
    · rw [edge_of_le hl] at hzero
      simp at hzero
      omega
    · rw [edge_comm x y,edge_of_le hl] at hzero
      simp at hzero
      omega
  · exact h.2
  · omega

/-- Every known triangle in a triangle-free-seed, clean snapshot has an
ordinary latest vertex and its two other labels are exactly the older
parents. This chooses the latest vertex explicitly (for edge budget). -/
theorem latest_of_known_face {rev : List (Event O)} (S : Snapshot A rev) (o : O)
    (hk : faceVerts (A.kind o) ⊆ S.state.known) :
    ∃ z a b, z ∈ faceVerts (A.kind o) ∧ 0 < S.state.data.rank z ∧ a ≠ b ∧
      S.state.data.parents z = {a,b} ∧
      faceVerts (A.kind o) = insert z (S.state.data.parents z) ∧
      S.state.data.rank a < S.state.data.rank z ∧ S.state.data.rank b < S.state.data.rank z := by
  let T := A.kind o
  have hOrd := ordinary_of_clean_face A S o hk
  have ha : T.a ∈ faceVerts T := by simp
  have hb : T.b ∈ faceVerts T := by simp
  have hc : T.c ∈ faceVerts T := by simp
  have hM {a b z : Nat} (ha : a ∈ faceVerts T) (hb : b ∈ faceVerts T) (hz : z ∈ faceVerts T)
      (hab : a ≠ b) (hra : S.state.data.rank a < S.state.data.rank z)
      (hrb : S.state.data.rank b < S.state.data.rank z) :
      S.state.data.parents z = {a,b} ∧
        faceVerts T = insert z (S.state.data.parents z) := by
    have haz : a ≠ z := by rintro rfl; omega
    have hbz : b ≠ z := by rintro rfl; omega
    have hA := latest_parent_from_ordinary
      (hOrd (edge_mem_faceEdges_iff.mpr ⟨ha,hz,haz⟩)) hra
    have hB := latest_parent_from_ordinary
      (hOrd (edge_mem_faceEdges_iff.mpr ⟨hb,hz,hbz⟩)) hrb
    have hEq : ({a,b} : Finset Nat) = S.state.data.parents z := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp at hx
        rcases hx with rfl | rfl <;> assumption
      · simpa [hab] using S.state.data.parentBound z
    refine ⟨hEq.symm,?_⟩
    rw [← hEq]
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [faceVerts_card]
      simp [hab,haz.symm,hbz.symm]
  let R := S.state.data.rank
  have hs : ¬(R T.a = 0 ∧ R T.b = 0 ∧ R T.c = 0) := by
    intro h
    apply S.triangleFree T
    intro e he
    have hh := hOrd he
    have hlt := face_order _ _ he
    have heq : edge e.1 e.2 = e := edge_of_le hlt.le
    rw [← heq] at hh
    obtain ⟨h1,h2⟩ := face_edge_endpoints he
    have h0 (x : Nat) (hx : x ∈ faceVerts T) : R x = 0 := by
      simp only [mem_faceVerts] at hx
      rcases hx with rfl | rfl | rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    have h1R := h0 e.1 h1
    have h2R := h0 e.2 h2
    rcases S.state.data.ordinaryShape _ _ hh with hs | hs | hs
    · exact heq ▸ hs
    · have hS := hs.1
      change R e.1 < R e.2 at hS
      omega
    · have hS := hs.1
      change R e.2 < R e.1 at hS
      omega
  have hab : 0 < R T.a → R T.a ≠ R T.b := fun h he => T.ab.ne (S.state.data.uniqueRank _ _ h he)
  have hac : 0 < R T.a → R T.a ≠ R T.c := fun h he => (T.ab.trans T.bc).ne (S.state.data.uniqueRank _ _ h he)
  have hbc : 0 < R T.b → R T.b ≠ R T.c := fun h he => T.bc.ne (S.state.data.uniqueRank _ _ h he)
  have hCases : (R T.a < R T.c ∧ R T.b < R T.c) ∨
      (R T.a < R T.b ∧ R T.c < R T.b) ∨
      (R T.b < R T.a ∧ R T.c < R T.a) := by omega
  rcases hCases with hh | hh | hh
  · obtain ⟨h1,h2⟩ := hM ha hb hc T.ab.ne hh.1 hh.2
    exact ⟨T.c,T.a,T.b,hc,hh.1.pos,T.ab.ne,h1,h2,hh.1,hh.2⟩
  · obtain ⟨h1,h2⟩ := hM ha hc hb (T.ab.trans T.bc).ne hh.1 hh.2
    exact ⟨T.b,T.a,T.c,hb,hh.1.pos,(T.ab.trans T.bc).ne,h1,h2,hh.1,hh.2⟩
  · obtain ⟨h1,h2⟩ := hM hb hc ha T.bc.ne hh.1 hh.2
    exact ⟨T.a,T.b,T.c,ha,hh.1.pos,T.bc.ne,h1,h2,hh.1,hh.2⟩

/-- An entered call has a latest recorded birth whose two parents are
strictly older, provided its raw read really belongs to the same clean
prefix. -/
theorem register_entered {rev : List (Event O)} (S : Snapshot A rev) (o : O)
    (he : .enter o ∈ rev) (hr : o ∈ words rev) :
    ∃ (z : Nat) (hz : 0 < S.state.data.rank z),
      (S.owners.birth z hz).occ = o ∧
      S.state.data.rank (S.owners.birth z hz).a < S.state.data.rank z ∧
      S.state.data.rank (S.owners.birth z hz).b < S.state.data.rank z := by
  classical
  let T := A.kind o
  have hCard : (A.focus (A.nextCall o)).card = 2 := by
    rw [A.childFocus,Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (A.pivotFace o)),faceEdges_card]
    simp
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (A.focus (A.nextCall o)).card)
  have haOrd := S.active _ _ ha (Or.inr ⟨o,he,rfl⟩)
  have hbOrd := S.active _ _ hb (Or.inr ⟨o,he,rfl⟩)
  have hav := S.state.ordinaryKnown _ haOrd.1
  have hbv := S.state.ordinaryKnown _ hbOrd.1
  have hh (e : Edge) (he : e ∈ A.focus (A.nextCall o)) : e ∈ faceEdges T := by
    rw [A.childFocus] at he
    exact (Finset.mem_sdiff.mp he).1
  have hK := two_focus_resources_enroll_face (hh a ha) (hh b hb) hab
    hav.1 hav.2 hbv.1 hbv.2
  obtain ⟨z,x,y,hzFace,hz,hxy,hPar,hV,hx,hy⟩ := latest_of_known_face A S o hK
  let B := S.owners.birth z hz
  have hKind : A.kind o = A.kind B.occ := by
    apply offer_eq_of_verts_eq
    rw [hV,B.vertices,B.parents]
    ext x
    simp
    tauto
  have hFace := hKind.symm ▸ A.pivotFace B.occ
  have hP1 := birth_owner_avoids_latest A.toTapeView S.owners o z hz hV (S.reads o hr).2
  have hP2 : (A.pivot B.occ).1 ≠ z ∧ (A.pivot B.occ).2 ≠ z := by
    rw [B.pivot]
    rcases le_total B.a B.b with h | h
    · simpa only [edge_of_le h] using And.intro B.az B.bz
    · simpa only [edge_comm B.a B.b,edge_of_le h] using And.intro B.bz B.az
  have hp := birth_pivot_unique hzFace (A.pivotFace o) hFace hP1.1 hP1.2 hP2.1 hP2.2
  have hc : A.ownerCall o = A.ownerCall B.occ := by
    rw [← (S.reads o hr).2,hp,B.pivot,B.prior]
  have hPa : B.a ∈ S.state.data.parents z := by rw [B.parents]; simp
  have hPb : B.b ∈ S.state.data.parents z := by rw [B.parents]; simp
  rw [hPar] at hPa hPb
  simp only [Finset.mem_insert,Finset.mem_singleton] at hPa hPb
  refine ⟨z,hz,(A.uniq o B.occ hc hKind).symm,?_ ,?_⟩
  · change S.state.data.rank B.a < S.state.data.rank z
    rcases hPa with h | h
    · exact h.symm ▸ hx
    · exact h.symm ▸ hy
  · change S.state.data.rank B.b < S.state.data.rank z
    rcases hPb with h | h
    · exact h.symm ▸ hx
    · exact h.symm ▸ hy

/-- The positive resources paid to the prefix keep exactly two
spokes for every distinct registered old birth, two more for the
defective new birth, and the chosen extra edge. No discarded physical
edge of the host is restored when making this support. -/
theorem selected_defect_scaffold {rev : List (Event O)} {o : O}
    (G : ExtraAt A rev o) (m : ℕ) (chosen : Fin m → O)
    (hInj : Function.Injective chosen)
    (hEntered : ∀ i, .enter (chosen i) ∈ rev)
    (hRead : ∀ i, chosen i ∈ words rev) :
    ∃ (label : Fin m → Nat) (parent : Fin m → Bool → Nat),
      Function.Injective label ∧ (∀ i, label i ∈ G.before.state.known) ∧
      (∀ i, faceVerts (A.kind (chosen i)) = {parent i false,parent i true,label i}) ∧
      (G.before.state.data.seed ∪ birthResources label parent ∪
        {edge G.z G.a,edge G.z G.b,edge G.z G.y} : Finset Edge) ⊆ A.H ∧
      (G.before.state.data.seed ∪ birthResources label parent ∪
        {edge G.z G.a,edge G.z G.b,edge G.z G.y} : Finset Edge).card =
          G.before.state.data.seed.card + 2*(m+1) + 1 := by
  classical
  let S := G.before
  choose z hz hOcc hRa hRb using
    (fun i : Fin m => register_entered A S (chosen i) (hEntered i) (hRead i))
  let B (i : Fin m) := S.owners.birth (z i) (hz i)
  let parent (i : Fin m) (j : Bool) : Nat := if j then (B i).b else (B i).a
  have hzi (i : Fin m) : z i ∈ S.state.known := S.owners.rankKnown _ (hz i)
  have hzI : Function.Injective z := by
    intro i j heq
    apply hInj
    calc
      chosen i = (B i).occ := (hOcc i).symm
      _ = (B j).occ := by
        let origin (w : Nat) : Option O :=
          if h : 0 < S.state.data.rank w then some (S.owners.birth w h).occ else none
        have hh := congrArg origin heq
        apply Option.some.inj
        simpa only [origin,dite_eq_left (hz i),dite_eq_left (hz j)] using hh
      _ = chosen j := hOcc j
  have hinj (i : Fin m) : Function.Injective (parent i) := by
    intro a b hh
    cases a <;> cases b <;> simp [parent] at hh ⊢
    · exact ((B i).ab hh).elim
    · exact ((B i).ab hh.symm).elim
  have hOld (i : Fin m) (j : Bool) : S.state.data.rank (parent i j) < S.state.data.rank (z i) := by
    cases j
    · exact hRa i
    · exact hRb i
  have hc (i : Fin m) : faceVerts (A.kind (chosen i)) = {parent i false,parent i true,z i} := by
    rw [← hOcc i]
    exact (B i).vertices
  have hResourceOrd : birthResources z parent ⊆ S.state.data.ordinary := by
    intro e he
    obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp he
    have hPar (b : Bool) : parent i b ∈ S.state.known := by
      cases b
      · exact (B i).aOld
      · exact (B i).bOld
    have hFace : edge (z i) (parent i b) ∈ faceEdges (A.kind (chosen i)) := by
      apply edge_mem_faceEdges_iff.mpr
      refine ⟨?_,?_,?_⟩
      · rw [hc]
        simp
      · rw [hc]
        cases b <;> simp [parent]
      · intro he
        have hh := hOld i b
        rw [← he] at hh
        exact lt_irrefl _ hh
    have hne : z i ≠ parent i b := (edge_mem_faceEdges_iff.mp hFace).2.2
    exact (S.agreement _ (hzi i) _ (hPar b) hne).mp (A.live _ hFace)
  let old := S.state.data.seed ∪ birthResources z parent
  have hOldOrd : old ⊆ S.state.data.ordinary := Finset.union_subset S.state.data.seedOrdinary hResourceOrd
  let new : Finset Edge := {edge G.z G.a,edge G.z G.b,edge G.z G.y}
  have hDis : Disjoint old new := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hNew
    have hKnown := S.state.ordinaryKnown e (hOldOrd he)
    have hh (w : Nat) (he : e = edge G.z w) : G.z ∈ S.state.known := by
      subst e
      rcases le_total G.z w with h | h
      · rw [edge_of_le h] at hKnown
        exact hKnown.1
      · rw [edge_comm G.z w,edge_of_le h] at hKnown
        exact hKnown.2
    simp only [new,Finset.mem_insert,Finset.mem_singleton] at hNew
    exact G.zNew (hNew.elim (hh G.a) (fun h => h.elim (hh G.b) (hh G.y)))
  have hzy : G.z ≠ G.y := fun h => G.zNew (h.symm ▸ G.yOld)
  have hN : new.card = 3 := by
    have h₁ : edge G.z G.a ≠ edge G.z G.b := by
      simp [edge_eq_iff,G.ab,G.zb]
    have h₂ : edge G.z G.a ≠ edge G.z G.y := by
      simp [edge_eq_iff,G.ya.symm,hzy]
    have h₃ : edge G.z G.b ≠ edge G.z G.y := by
      simp [edge_eq_iff,G.yb.symm,hzy]
    simp [new,h₁,h₂,h₃]
  refine ⟨z,parent,hzI,hzi,hc,?_ ,?_⟩
  · change old ∪ new ⊆ A.H
    apply Finset.union_subset
    · intro e he
      have heO := hOldOrd he
      have hKnown := S.state.ordinaryKnown e heO
      have hlt := S.state.data.ordinaryCanonical _ heO
      have heq : edge e.1 e.2 = e := edge_of_le hlt.le
      apply heq ▸ (S.agreement _ hKnown.1 _ hKnown.2 hlt.ne).mpr _
      exact heq.symm ▸ heO
    · intro e he
      have hf := G.vertices
      have hz : G.z ∈ faceVerts (A.kind o) := by rw [hf]; simp
      have ha : G.a ∈ faceVerts (A.kind o) := by rw [hf]; simp
      have hb : G.b ∈ faceVerts (A.kind o) := by rw [hf]; simp
      simp only [new,Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact A.live o (edge_mem_faceEdges_iff.mpr ⟨hz,ha,G.za⟩)
      · exact A.live o (edge_mem_faceEdges_iff.mpr ⟨hz,hb,G.zb⟩)
      · exact G.extra
  · change (old ∪ new).card = _
    rw [Finset.card_union_of_disjoint hDis,hN]
    have hD := birthResources_disjoint_seed S.state.data.seed z parent S.state.data.rank
      S.state.data.seedInitial hz
    have hc' : old.card = S.state.data.seed.card + 2*m := by
      unfold old
      rw [Finset.card_union_of_disjoint hD,
        birthResources_card z parent S.state.data.rank hzI hinj hOld]
    rw [hc']
    change S.state.data.seed.card + 2*m + 3 = S.state.data.seed.card + 2*(m+1)+1
    omega

section CanonicalTape

open VisitUnique

variable {Root : Type u} {V : Type v} [LinearOrder V]
variable {g : Graph} {os : List Offer} {L : Nat}

theorem words_of_read {O : Type*} {events : List (Event O)} {o : O}
    (h : .read o ∈ events) : o ∈ words events := by
  induction events with
  | nil => simp at h
  | cons e ev ih =>
    rcases List.mem_cons.mp h with hh | hh
    · subst e
      rw [words_read_cons]
      exact List.mem_cons_self
    · cases e with
      | enter q => rw [words_enter_cons]; exact ih hh
      | read q => rw [words_read_cons]; exact List.mem_cons_of_mem _ (ih hh)

theorem earlier_read_survives_prefix {O : Type*} {tr pre : List (Event O)} {o : O}
    (hn : tr.Nodup) (hp : pre <+: tr)
    (he : .enter o ∈ pre) (hs : [.read o,.enter o] <+ tr) : .read o ∈ pre := by
  obtain ⟨x,y,hPre⟩ := List.append_of_mem he
  obtain ⟨z,hFull⟩ := hp
  have hEq : tr = x ++ .enter o :: (y++z) := by rw [← hFull,hPre]; simp [List.append_assoc]
  have hRead := pair_sublist_before_split (hEq ▸ hn) (hEq ▸ hs)
  rw [hPre]
  exact List.mem_append_left _ hRead

private theorem typed_prior_word
    (r s : Call Root g os L) (fuel : Nat) (t u : V) (get : Address Root g os L → V)
    (hCapR : fuel + r.history.back.length ≤ L+1) (hCapS : fuel + s.history.back.length ≤ L+1)
    (hRoots : r.root ≠ s.root)
    (pre : List (Event (Op Root g os L)))
    (hp : pre.map erase <+:
      (canonicalVisits r fuel t get).1 ++ (canonicalVisits s fuel u get).1)
    (o : Op Root g os L) (h : .enter o ∈ pre) :
    o ∈ words pre.reverse := by
  let tr := (canonicalVisits r fuel t get).1 ++ (canonicalVisits s fuel u get).1
  have he : .enter o.1 ∈ pre.map erase := List.mem_map.mpr ⟨.enter o,h,rfl⟩
  have ho : .enter o.1 ∈ tr := hp.sublist.subset he
  have hOrder : [.read o.1,.enter o.1] <+ tr := by
    rcases List.mem_append.mp ho with hl | hr
    · exact (canonical_entry_has_prior_read r fuel t get o.1 hl).trans
        (List.sublist_append_left _ _)
    · exact (canonical_entry_has_prior_read s fuel u get o.1 hr).trans
        (List.sublist_append_right _ _)
  have hm := earlier_read_survives_prefix
    (two_canonical_replays_nodup r s fuel t u get hCapR hCapS hRoots) hp he hOrder
  obtain ⟨x, hx,heq⟩ := List.mem_map.mp hm
  have hh : x = .read o := erase_injective (heq.trans (by rfl))
  exact words_of_read (List.mem_reverse.mpr (hh ▸ hx))

/-- The exact cardinality statement with the earlier-read assumption
discharged for the actual two canonical root transcripts. -/
theorem actual_defect_scaffold
    (hinit : ∀ a ∈ os, Eligible g a)
    (r s : Call Root g os L) (fuel : Nat) (t u : V) (get : Address Root g os L → V)
    (hCapR : fuel + r.history.back.length ≤ L+1) (hCapS : fuel + s.history.back.length ≤ L+1)
    (hRoots : r.root ≠ s.root)
    (pre : List (Event (Op Root g os L)))
    (hp : pre.map erase <+:
      (canonicalVisits r fuel t get).1 ++ (canonicalVisits s fuel u get).1)
    {o : Op Root g os L} (G : ExtraAt (spec hinit (fun x => x = r ∨ x = s)) pre.reverse o)
    (m : Nat) (chosen : Fin m → Op Root g os L) (hinj : Function.Injective chosen)
    (hEntered : ∀ i, .enter (chosen i) ∈ pre) :
    ∃ (label : Fin m → Nat) (parent : Fin m → Bool → Nat),
      Function.Injective label ∧ (∀ i, label i ∈ G.before.state.known) ∧
      (∀ i, faceVerts (chosen i).1.2.1 = {parent i false,parent i true,label i}) ∧
      (G.before.state.data.seed ∪ birthResources label parent ∪
        {edge G.z G.a,edge G.z G.b,edge G.z G.y} : Finset Edge) ⊆ g.toFinset ∧
      (G.before.state.data.seed ∪ birthResources label parent ∪
        {edge G.z G.a,edge G.z G.b,edge G.z G.y} : Finset Edge).card =
          G.before.state.data.seed.card + 2*(m+1) + 1 := by
  exact selected_defect_scaffold _ G m chosen hinj
    (fun i => List.mem_reverse.mpr (hEntered i))
    (fun i => typed_prior_word r s fuel t u get hCapR hCapS hRoots pre hp (chosen i) (hEntered i))

end CanonicalTape

end
end JSP960.BookSingleSurvival.RegisteredSupport
