module

public import BookJointSurvivalBirths
public import BookJointSurvivalFootprints
@[expose] public section

/-!
Reconstruct the ordinary/extra split from a chronological list of
genuine first introductions. No geometry is enrolled at an eager read.
-/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

structure BirthLog (m : ℕ) where
  host : Finset Edge
  seed : Finset Edge
  initial : Finset ℕ
  label : Fin m → ℕ
  parent : Fin m → Bool → ℕ
  rank : ℕ → ℕ
  hostCanonical : ∀ e ∈ host, e.1 < e.2
  seedWithin : seed ⊆ within initial host
  initRank : ∀ x ∈ initial, rank x = 0
  labelInj : Function.Injective label
  twoParents : ∀ i, Function.Injective (parent i)
  freshRank : ∀ i, 0 < rank (label i)
  rankInj : ∀ x y, 0 < rank x → rank x = rank y → x = y
  older : ∀ i j, rank (parent i j) < rank (label i)
  parentsEnrolled : ∀ i j, parent i j ∈ initial ∪ Finset.univ.image label
  pivotInHost : ∀ i, edge (parent i false) (parent i true) ∈ host
  birthsInHost : birthResources label parent ⊆ host

noncomputable def BirthLog.backSlots {m : ℕ} (L : BirthLog m) (x : ℕ) : Finset ℕ := by
  classical
  exact if hx : ∃ i, L.label i = x then {L.parent (Classical.choose hx) false,
      L.parent (Classical.choose hx) true} else ∅

theorem BirthLog.backSlots_at_birth {m : ℕ} (L : BirthLog m) (i : Fin m) :
    L.backSlots (L.label i) = {L.parent i false,L.parent i true} := by
  classical
  have hx : ∃ j, L.label j = L.label i := ⟨i,rfl⟩
  have h := L.labelInj (Classical.choose_spec hx)
  simp [backSlots,hx,h]

theorem BirthLog.backSlots_card {m : ℕ} (L : BirthLog m) (x : ℕ) :
    (L.backSlots x).card ≤ 2 := by
  classical
  by_cases h : ∃ i, L.label i = x
  · rw [backSlots,dite_eq_left h]
    exact Finset.card_le_two
  · simp [backSlots,h]

def BirthLog.enrolled {m : ℕ} (L : BirthLog m) : Finset ℕ :=
  L.initial ∪ Finset.univ.image L.label

def BirthLog.ordinary {m : ℕ} (L : BirthLog m) : Finset Edge :=
  L.seed ∪ birthResources L.label L.parent

def BirthLog.extra {m : ℕ} (L : BirthLog m) : Finset Edge :=
  within L.enrolled L.host \ L.ordinary

theorem BirthLog.ordinaryWithin {m : ℕ} (L : BirthLog m) :
    L.ordinary ⊆ within L.enrolled L.host := by
  intro g hg
  rcases Finset.mem_union.mp hg with hg | hg
  · obtain ⟨he,h1,h2⟩ := Finset.mem_filter.mp (L.seedWithin hg)
    exact Finset.mem_filter.mpr ⟨he,Finset.mem_union_left _ h1,Finset.mem_union_left _ h2⟩
  · obtain ⟨⟨i,j⟩,_,heq⟩ := Finset.mem_image.mp hg
    have hP := L.parentsEnrolled i j
    have hL : L.label i ∈ L.enrolled := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    have hm := L.birthsInHost hg
    change edge (L.label i) (L.parent i j) = g at heq
    subst g
    apply Finset.mem_filter.mpr
    refine ⟨hm,?_⟩
    rcases le_total (L.label i) (L.parent i j) with hl | hl
    · rw [edge_of_le hl]
      exact ⟨hL,hP⟩
    · rw [edge_comm (L.label i),edge_of_le hl]
      exact ⟨hP,hL⟩

theorem BirthLog.enrolled_partition {m : ℕ} (L : BirthLog m) :
    L.ordinary ∪ L.extra = within L.enrolled L.host := by
  unfold BirthLog.extra
  exact Finset.union_sdiff_of_subset L.ordinaryWithin

noncomputable def BirthLog.asEnrollment {m : ℕ} (L : BirthLog m) : Enrollment := {
  seed := L.seed
  ordinary := L.ordinary
  extra := L.extra
  rank := L.rank
  parents := L.backSlots
  seedOrdinary := Finset.subset_union_left
  disjoint := Finset.disjoint_sdiff
  seedInitial := fun e he => by
    have h := (Finset.mem_filter.mp (L.seedWithin he)).2
    exact ⟨L.initRank _ h.1,L.initRank _ h.2⟩
  ordinaryCanonical := fun e he => L.hostCanonical e (Finset.mem_filter.mp (L.ordinaryWithin he)).1
  ordinaryShape := fun x y h => by
    rcases Finset.mem_union.mp h with h | h
    · exact Or.inl h
    obtain ⟨⟨i,j⟩,_,hEq⟩ := Finset.mem_image.mp h
    change edge (L.label i) (L.parent i j) = edge x y at hEq
    have hM : L.parent i j ∈ L.backSlots (L.label i) := by
      rw [L.backSlots_at_birth i]
      cases j <;> simp
    rcases edge_eq_iff.mp hEq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · subst x
      subst y
      exact Or.inr (Or.inr ⟨L.older i j,hM⟩)
    · subst x
      subst y
      exact Or.inr (Or.inl ⟨L.older i j,hM⟩)
  uniqueRank := L.rankInj
  parentBound := L.backSlots_card
}

theorem BirthLog.known_face_registered {m : ℕ} (L : BirthLog m) (t : Offer)
    (hHost : faceEdges t ⊆ L.host) (hSeen : faceVerts t ⊆ L.enrolled) :
    faceEdges t ⊆ L.ordinary ∪ L.extra := by
  rw [L.enrolled_partition]
  intro e he
  have hh := face_edge_endpoints he
  exact Finset.mem_filter.mpr ⟨hHost he,hSeen hh.1,hSeen hh.2⟩

/-- Stop before evaluating the overshooting birth. A face involving its
fresh label cannot create a repeated eager type among two different
previously completed focus resources; there is no need to record its
unused extra edges in that earlier witness. -/
theorem fresh_overshoot_cannot_repeat {enrolled : Finset ℕ} {t : Offer} {e f : Edge} {z : ℕ}
    (hz : z ∈ faceVerts t) (hNew : z ∉ enrolled)
    (he : e ∈ faceEdges t) (hf : f ∈ faceEdges t)
    (he1 : e.1 ∈ enrolled) (he2 : e.2 ∈ enrolled)
    (hf1 : f.1 ∈ enrolled) (hf2 : f.2 ∈ enrolled) : e = f := by
  by_contra hne
  exact hNew ((two_focus_resources_enroll_face he hf hne he1 he2 hf1 hf2) hz)


/-- Every actually born resource has the unique registered pivot. A
compressed parent forest suffices for resource attachment and ancestry;
birth-factor nodes may separately be retained for timing. -/
noncomputable def BirthLog.resourceParent {m : ℕ} (L : BirthLog m) (g : Edge) : Option Edge := by
  classical
  exact if hg : ∃ p : Fin m × Bool, edge (L.label p.1) (L.parent p.1 p.2) = g then
    let p := Classical.choose hg
    some (edge (L.parent p.1 false) (L.parent p.1 true))
  else none

theorem BirthLog.birth_code_injective {m : ℕ} (L : BirthLog m) :
    Function.Injective (fun p : Fin m × Bool => edge (L.label p.1) (L.parent p.1 p.2)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  rcases edge_eq_iff.mp h with hp | hp
  · have hIdx := L.labelInj hp.1
    change i = j at hIdx
    subst j
    have hRole := L.twoParents i hp.2
    change a = b at hRole
    subst b
    rfl
  · have ht := L.older i a
    rw [hp.1,hp.2] at ht
    exact (Nat.not_lt_of_ge ht.le (L.older j b)).elim

theorem BirthLog.resourceParent_birth {m : ℕ} (L : BirthLog m) (i : Fin m) (b : Bool) :
    L.resourceParent (edge (L.label i) (L.parent i b)) =
      some (edge (L.parent i false) (L.parent i true)) := by
  classical
  have h : ∃ p : Fin m × Bool, edge (L.label p.1) (L.parent p.1 p.2) =
      edge (L.label i) (L.parent i b) := ⟨(i,b),rfl⟩
  have he : Classical.choose h = (i,b) := L.birth_code_injective (Classical.choose_spec h)
  simp [resourceParent,h,he]

def BirthLog.resourceRank {m : ℕ} (L : BirthLog m) (g : Edge) : ℕ :=
  max (L.rank g.1) (L.rank g.2)

theorem BirthLog.resourceRank_edge {m : ℕ} (L : BirthLog m) (x y : ℕ) :
    L.resourceRank (edge x y) = max (L.rank x) (L.rank y) := by
  rcases le_total x y with hl | hl
  · rw [edge_of_le hl]
    rfl
  · rw [edge_comm x y,edge_of_le hl]
    exact max_comm ..

private theorem BirthLog.parent_coordinates {m : ℕ} (L : BirthLog m) {g e : Edge}
    (h : L.resourceParent g = some e) :
    ∃ i : Fin m, ∃ b : Bool, g = edge (L.label i) (L.parent i b) ∧
      e = edge (L.parent i false) (L.parent i true) := by
  classical
  by_cases hg : ∃ p : Fin m × Bool, edge (L.label p.1) (L.parent p.1 p.2) = g
  · let p := Classical.choose hg
    have hEq : edge (L.label p.1) (L.parent p.1 p.2) = g := Classical.choose_spec hg
    rw [resourceParent,dite_eq_left hg] at h
    exact ⟨p.1,p.2,hEq.symm,(Option.some.inj h).symm⟩
  · simp [resourceParent,hg] at h

/-- The forest is defined on physical registered resources, not on
independent occurrence IDs. Its acyclicity is strict enrollment rank. -/
noncomputable def BirthLog.asResourceForest {m : ℕ} (L : BirthLog m) : ResourceForest Edge := {
  nodes := within L.enrolled L.host
  parent := L.resourceParent
  depth := L.resourceRank
  closed := fun g _ e h => by
    obtain ⟨i,b,he,hp⟩ := L.parent_coordinates h
    have h0 := L.parentsEnrolled i false
    have h1 := L.parentsEnrolled i true
    rw [hp]
    apply Finset.mem_filter.mpr
    refine ⟨L.pivotInHost i,?_⟩
    rcases le_total (L.parent i false) (L.parent i true) with hl | hl
    · rw [edge_of_le hl]
      exact ⟨h0,h1⟩
    · rw [edge_comm,edge_of_le hl]
      exact ⟨h1,h0⟩
  depth_strict := fun g _ e h => by
    obtain ⟨i,b,he,hp⟩ := L.parent_coordinates h
    rw [he,hp,L.resourceRank_edge,L.resourceRank_edge,max_eq_left (L.older i b).le]
    exact max_lt_iff.mpr ⟨L.older i false,L.older i true⟩
}


end JSP960.BookJointSurvival

