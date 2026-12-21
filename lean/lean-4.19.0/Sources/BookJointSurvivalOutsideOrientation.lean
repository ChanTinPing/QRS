module

public import BookJointSurvivalActualChains
@[expose] public section

/-! Chronological off-core orientation. A physical resource outside the
ancestrally closed repair core can only be entered with its unique birth
face as omitted parent. Backward pivot reentry would first require an
outside newborn spoke whose caller already omits that same face. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual

def BirthLog.bornEdge {m : ℕ} (L : BirthLog m) (i : Fin m) (b : Bool) : Edge :=
  edge (L.label i) (L.parent i b)

def BirthLog.birthVertices {m : ℕ} (L : BirthLog m) (i : Fin m) : Finset ℕ :=
  {L.label i,L.parent i false,L.parent i true}

def BirthLog.ownsType {m : ℕ} (L : BirthLog m) (e : Edge) (T : Offer) : Prop :=
  ∃ i b, e = L.bornEdge i b ∧ faceVerts T = L.birthVertices i

theorem BirthLog.ownsType_unique {m : ℕ} (L : BirthLog m) {e : Edge} {T U : Offer}
    (ht : L.ownsType e T) (hu : L.ownsType e U) : T = U := by
  obtain ⟨i,b,hi,ht⟩ := ht
  obtain ⟨j,c,hj,hu⟩ := hu
  have he : (i,b) = (j,c) := L.birth_code_injective (hi.symm.trans hj)
  have hi' : i = j := congrArg Prod.fst he
  exact offer_eq_of_verts_eq (ht.trans ((congrArg L.birthVertices hi').trans hu.symm))

theorem BirthLog.bornEdge_ordinary {m : ℕ} (L : BirthLog m) (i : Fin m) (b : Bool) :
    L.bornEdge i b ∈ L.ordinary :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,b),Finset.mem_univ _,rfl⟩)

theorem BirthLog.bornEdge_not_seed {m : ℕ} (L : BirthLog m) (i : Fin m) (b : Bool) :
    L.bornEdge i b ∉ L.seed := by
  intro h
  have he := L.seed_is_root h
  change L.resourceParent (edge (L.label i) (L.parent i b)) = none at he
  rw [L.resourceParent_birth] at he
  cases he

theorem BirthLog.birthFace_edges {m : ℕ} (L : BirthLog m) (i : Fin m) {T : Offer}
    (h : faceVerts T = L.birthVertices i) :
    faceEdges T = {edge (L.parent i false) (L.parent i true),L.bornEdge i false,L.bornEdge i true} := by
  have h0 : L.parent i false ∈ faceVerts T := by rw [h]; simp [BirthLog.birthVertices]
  have h1 : L.parent i true ∈ faceVerts T := by rw [h]; simp [BirthLog.birthVertices]
  have hz : L.label i ∈ faceVerts T := by rw [h]; simp [BirthLog.birthVertices]
  have hne : L.parent i false ≠ L.parent i true := fun he => by
    have hb := L.twoParents i he
    cases hb
  have hO (b : Bool) : L.parent i b ≠ L.label i := by
    intro hc
    exact (L.older i b).ne (congrArg L.rank hc)
  rw [faceEdges_eq_of_three h0 h1 hz hne (hO false) (hO true)]
  simp [BirthLog.bornEdge,edge_comm]

namespace Timeline
variable {O C : Type*}

def ReadyGood (G : C → Prop) (s : Ready C O) : Prop :=
  (∀ c ∈ s.1, G c) ∧ (∀ c o, (c,o) ∈ s.2 → G c)

theorem Causal.good_callers {next : O → C} {G : C → Prop} {s : Ready C O}
    {xs : List (Action C O)} (h : Causal next s xs)
    (hStart : ReadyGood G s)
    (hStep : ∀ c o, Action.invoke c o ∈ xs → G c → G (next o)) :
    (∀ c o, Action.read c o ∈ xs → G c) ∧
      (∀ c o, Action.invoke c o ∈ xs → G c) := by
  induction h with
  | nil => simp
  | @cons s e es hq _ ih =>
    have hSuffix : ∀ c o, Action.invoke c o ∈ es → G c → G (next o) :=
      fun c o h => hStep c o (List.mem_cons_of_mem _ h)
    cases e with
    | read c o =>
      have hG : G c := hStart.1 c hq
      have hNext : ReadyGood G (remember next s (.read c o)) := by
        refine ⟨hStart.1,?_⟩
        intro d p hp
        rcases Set.mem_insert_iff.mp hp with he | hh
        · have hv : d = c := congrArg Prod.fst he
          exact hv.symm ▸ hG
        · exact hStart.2 d p hh
      obtain ⟨hA,hB⟩ := ih hNext hSuffix
      constructor
      · intro d p hm
        rcases List.mem_cons.mp hm with he | hm
        · exact (Action.read.inj he).1.symm ▸ hG
        · exact hA d p hm
      · intro d p hm
        rcases List.mem_cons.mp hm with hh | hm
        · cases hh
        · exact hB d p hm
    | invoke c o =>
      have hG : G c := hStart.2 c o hq
      have hG' := hStep c o List.mem_cons_self hG
      have hNext : ReadyGood G (remember next s (.invoke c o)) := by
        refine ⟨?_,hStart.2⟩
        intro d hd
        rcases Set.mem_insert_iff.mp hd with rfl | hd
        · exact hG'
        · exact hStart.1 d hd
      obtain ⟨hA,hB⟩ := ih hNext hSuffix
      constructor
      · intro d p hm
        rcases List.mem_cons.mp hm with hh | hm
        · cases hh
        · exact hA d p hm
      · intro d p hm
        rcases List.mem_cons.mp hm with he | hm
        · exact (Action.invoke.inj he).1.symm ▸ hG
        · exact hB d p hm

variable {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

def outsideCanonical {m : ℕ} (L : BirthLog m) (core : Finset Edge) (c : C) : Prop :=
  ∀ e ∈ (P.data c).focus, e ∈ L.ordinary → e ∉ L.seed → e ∉ core →
    ∃ T, (P.data c).parent = some T ∧ L.ownsType e T

theorem outsideCanonical_step {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    (core : Finset Edge) (hMark : L.repairMarks offers ⊆ core)
    (hClosed : ∀ e ∈ core, ∀ p, L.resourceParent e = some p → p ∈ core)
    {c : C} {o : O} (ho : o ∈ P.catalog c)
    (hT : P.kind o ∈ offers) (hAd : L.asEnrollment.admitted (P.kind o))
    (hPrev : outsideCanonical P L core c) : outsideCanonical P L core (P.next o) := by
  classical
  intro e he hOrd _ hOut
  rw [P.childFocus c o ho] at he
  have heNew := Finset.mem_sdiff.mp he
  have heT : e ∈ faceEdges (P.kind o) := heNew.1
  have hB : L.asEnrollment.birthFace (P.kind o) := by
    by_contra hn
    exact hOut (hMark (Finset.mem_union_left _
      (exceptional_ordinary_contact_marked hT hAd hn heT hOrd)))
  obtain ⟨i,hFace⟩ := L.birthFace_index hB
  have hEdges := L.birthFace_edges i hFace
  rw [hEdges] at heT
  simp only [Finset.mem_insert,Finset.mem_singleton] at heT
  rcases heT with hPivot | hSpoke | hSpoke
  · obtain ⟨f,hf,hfT⟩ := (P.sound c o ho).2.2
    have hfFace : f ∈ faceEdges (P.kind o) := mem_faceEdges.mpr hfT
    rw [hEdges] at hfFace
    simp only [Finset.mem_insert,Finset.mem_singleton] at hfFace
    have false_from_side (b : Bool) (hSide : f = L.bornEdge i b) : False := by
      have hFOut : f ∉ core := by
        intro hfIn
        apply hOut
        apply hClosed f hfIn e
        rw [hSide,hPivot]
        exact L.resourceParent_birth i b
      obtain ⟨U,hParent,hOwn⟩ := hPrev f hf (hSide ▸ L.bornEdge_ordinary i b)
        (hSide ▸ L.bornEdge_not_seed i b) hFOut
      have hEq := L.ownsType_unique hOwn ⟨i,b,hSide,hFace⟩
      exact (P.sound c o ho).2.1 (hEq ▸ hParent.symm)
    rcases hfFace with hF | hF | hF
    · exact (heNew.2 ((hPivot.trans hF.symm) ▸ hf)).elim
    · exact (false_from_side false hF).elim
    · exact (false_from_side true hF).elim
  · exact ⟨P.kind o,P.childParent c o ho,i,false,hSpoke,hFace⟩
  · exact ⟨P.kind o,P.childParent c o ho,i,true,hSpoke,hFace⟩

/-- For a completed repaired transcript, off-core physical callers have
the actual birth-parent omission. In particular a reverse ordinary
birth transition cannot enter an outside resource. -/
theorem outsideCanonical_all_reads {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    (core : Finset Edge) (hMark : L.repairMarks offers ⊆ core)
    (hClosed : ∀ e ∈ core, ∀ p, L.resourceParent e = some p → p ∈ core)
    {xs : List (Action C O)} {seen : Finset ℕ} {roots : Set C}
    (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ L.seed)
    (h : Chronology P seen xs) (hc : Causal P.next (roots,∅) xs)
    (hAll : ∀ c o, Action.invoke c o ∈ xs →
      P.kind o ∈ offers ∧ L.asEnrollment.admitted (P.kind o)) :
    (∀ c o, Action.read c o ∈ xs → outsideCanonical P L core c) ∧
      (∀ c o, Action.invoke c o ∈ xs → outsideCanonical P L core c) := by
  apply hc.good_callers
  · refine ⟨?_,by simp⟩
    intro c hRoot e he _ hN
    exact (hN (hRoots c hRoot he)).elim
  · intro c o ho hG
    obtain ⟨u,v,hx⟩ := List.append_of_mem ho
    have hO := ((hx ▸ h : Chronology P seen (u++Action.invoke c o::v)).at_invoke P).1
    exact outsideCanonical_step P L offers core hMark hClosed hO (hAll c o ho).1 (hAll c o ho).2 hG

end Timeline
end JSP960.BookJointSurvival
