module

public import BookJointSurvivalPlaneEncoding
public import BookJointSurvivalRetainedScaffold
public import BookJointSurvivalPaidCount
@[expose] public section

/-! Insert a birth node between the real pivot and either of its retained
resources. Its root remains a seed or extra resource. The plane code
therefore has at most three symbols per distinct birth, apart from a
number of roots bounded by the true marked positions. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

def BirthLog.pivot {m : ℕ} (L : BirthLog m) (i : Fin m) : Edge :=
  edge (L.parent i false) (L.parent i true)

noncomputable def BirthLog.birthCode {m : ℕ} (L : BirthLog m) (e : Edge) :
    Option (Fin m × Bool) := by
  classical
  exact if h : ∃ p : Fin m × Bool, L.bornEdge p.1 p.2 = e
    then some (Classical.choose h) else none

theorem BirthLog.birthCode_at {m : ℕ} (L : BirthLog m) (i : Fin m) (b : Bool) :
    L.birthCode (L.bornEdge i b) = some (i,b) := by
  classical
  have h : ∃ p : Fin m × Bool, L.bornEdge p.1 p.2 = L.bornEdge i b := ⟨(i,b),rfl⟩
  have hEq : (fun p : Fin m × Bool => edge (L.label p.1) (L.parent p.1 p.2)) (Classical.choose h) =
      (fun p : Fin m × Bool => edge (L.label p.1) (L.parent p.1 p.2)) (i,b) := Classical.choose_spec h
  have hs := L.birth_code_injective hEq
  simp [BirthLog.birthCode,h,hs]

theorem BirthLog.birthCode_spec {m : ℕ} (L : BirthLog m) (e : Edge) (p : Fin m × Bool) :
    L.birthCode e = some p ↔ L.bornEdge p.1 p.2 = e := by
  constructor
  · intro hp
    classical
    unfold BirthLog.birthCode at hp
    split at hp
    · rename_i h
      rw [← Option.some.inj hp]
      exact Classical.choose_spec h
    · simp at hp
  · intro he
    rw [← he]
    exact L.birthCode_at p.1 p.2

theorem BirthLog.parent_is_code {m : ℕ} (L : BirthLog m) (e : Edge) :
    L.resourceParent e = (L.birthCode e).map (fun p => L.pivot p.1) := by
  classical
  unfold BirthLog.resourceParent BirthLog.birthCode BirthLog.bornEdge
  split <;> simp [BirthLog.pivot]

def edgeNodeEmbedding {m : ℕ} : Edge ↪ (Edge ⊕ Fin m) := ⟨Sum.inl,Sum.inl_injective⟩

def birthNodeEmbedding {m : ℕ} : Fin m ↪ (Edge ⊕ Fin m) := ⟨Sum.inr,Sum.inr_injective⟩

noncomputable def BirthLog.bipartiteParent {m : ℕ} (L : BirthLog m) :
    (Edge ⊕ Fin m) → Option (Edge ⊕ Fin m)
  | .inl e => (L.birthCode e).map (fun p => .inr p.1)
  | .inr i => some (.inl (L.pivot i))

def BirthLog.bipartiteDepth {m : ℕ} (L : BirthLog m) : (Edge ⊕ Fin m) → ℕ
  | .inl e => 2*L.resourceRank e
  | .inr i => 2*L.rank (L.label i)-1

theorem BirthLog.birth_pivot_retained {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    {i : Fin m} (hi : i ∈ L.retainedBirths marks) :
    L.pivot i ∈ L.asResourceForest.retain marks := by
  obtain ⟨b,hb⟩ := (Finset.mem_filter.mp hi).2
  exact L.asResourceForest.retain_closed marks _ hb _ (L.resourceParent_birth i b)

noncomputable def BirthLog.bipartiteRetention {m : ℕ} (L : BirthLog m) (marks : Finset Edge) :
    ResourceForest (Edge ⊕ Fin m) where
  nodes := ((L.asResourceForest.retain marks).map edgeNodeEmbedding) ∪
    ((L.retainedBirths marks).map birthNodeEmbedding)
  parent := L.bipartiteParent
  depth := L.bipartiteDepth
  closed := by
    classical
    intro x hx y hp
    cases x with
    | inl e =>
      have he : e ∈ L.asResourceForest.retain marks := by
        simpa [edgeNodeEmbedding,birthNodeEmbedding] using hx
      cases hc : L.birthCode e with
      | none => simp [BirthLog.bipartiteParent,hc] at hp
      | some p =>
        have heq := (L.birthCode_spec e p).mp hc
        have hi : p.1 ∈ L.retainedBirths marks :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.2,heq.symm ▸ he⟩
        simp only [BirthLog.bipartiteParent,hc] at hp
        change some (Sum.inr p.1) = some y at hp
        have hy := Option.some.inj hp
        subst y
        simp [edgeNodeEmbedding,birthNodeEmbedding,hi]
    | inr i =>
      have hi : i ∈ L.retainedBirths marks := by
        simpa [edgeNodeEmbedding,birthNodeEmbedding] using hx
      simp only [BirthLog.bipartiteParent,Option.some.injEq] at hp
      subst y
      simp [edgeNodeEmbedding,birthNodeEmbedding,L.birth_pivot_retained marks hi]
  depth_strict := by
    intro x _ y hp
    cases x with
    | inl e =>
      cases hc : L.birthCode e with
      | none => simp [BirthLog.bipartiteParent,hc] at hp
      | some p =>
        have heq := (L.birthCode_spec e p).mp hc
        simp only [BirthLog.bipartiteParent,hc] at hp
        change some (Sum.inr p.1) = some y at hp
        have hy := Option.some.inj hp
        subst y
        rw [← heq]
        change 2*L.rank (L.label p.1)-1 < 2*L.resourceRank (edge (L.label p.1) (L.parent p.1 p.2))
        rw [L.resourceRank_edge,max_eq_left (L.older p.1 p.2).le]
        have h := L.freshRank p.1
        omega
    | inr i =>
      simp only [BirthLog.bipartiteParent,Option.some.injEq] at hp
      subst y
      change 2*L.resourceRank (edge (L.parent i false) (L.parent i true)) < 2*L.rank (L.label i)-1
      rw [L.resourceRank_edge]
      have h0 := L.older i false
      have h1 := L.older i true
      omega

theorem BirthLog.retained_resources_card_le {m : ℕ} (L : BirthLog m) (marks : Finset Edge) :
    (L.asResourceForest.retain marks).card ≤ 2*(L.retainedBirths marks).card + marks.card := by
  classical
  let R := L.asResourceForest.retain marks
  have hCover : R ⊆ L.selectedBirthResources (L.retainedBirths marks) ∪ roots R L.resourceParent := by
    intro e he
    cases hP : L.resourceParent e with
    | none =>
      apply Finset.mem_union_right
      simpa [roots] using And.intro he hP
    | some p =>
      obtain ⟨i,b,heq⟩ := L.has_birthCode_if_parent hP
      have hi : i ∈ L.retainedBirths marks :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,heq ▸ he⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(i,b),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,heq.symm⟩)
  have hR := branching_roots_le_leaves R L.resourceParent (L.asResourceForest.retain_closed marks)
  have hM := Finset.card_le_card (L.asResourceForest.retained_leaves_marked marks)
  have hC := (Finset.card_le_card hCover).trans (Finset.card_union_le ..)
  rw [L.selectedBirthResources_card] at hC
  change (leaves R L.resourceParent).card ≤ marks.card at hM
  change R.card ≤ _
  omega

theorem BirthLog.bipartite_size_le {m : ℕ} (L : BirthLog m) (marks : Finset Edge) :
    (L.bipartiteRetention marks).nodes.card ≤ 3*(L.retainedBirths marks).card + marks.card := by
  have h := L.retained_resources_card_le marks
  have hC := Finset.card_union_le ((L.asResourceForest.retain marks).map (edgeNodeEmbedding (m := m)))
    ((L.retainedBirths marks).map birthNodeEmbedding)
  rw [Finset.card_map,Finset.card_map] at hC
  change (((L.asResourceForest.retain marks).map edgeNodeEmbedding) ∪
    ((L.retainedBirths marks).map birthNodeEmbedding)).card ≤ _
  omega

theorem BirthLog.actual_plane_witness {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    (a : ℕ) (hSparse : ∀ U, (within U L.seed).card ≤ a*U.card) :
    let marks := L.repairMarks offers
    ∃ F : LabelledPlane (Edge ⊕ Fin m), F.preorder.Nodup ∧
      F.shape.size ≤ 3*(L.retainedBirths marks).card + (2*a+12)*L.extra.card ∧
      ∀ x p, (x,p) ∈ F.entries none ↔
        x ∈ (L.bipartiteRetention marks).nodes ∧ L.bipartiteParent x = p := by
  intro marks
  obtain ⟨F,hN,hS,hP⟩ := labelled_plane_exact_size (L.bipartiteRetention marks)
  refine ⟨F,hN,?_ ,hP⟩
  rw [hS]
  exact (L.bipartite_size_le marks).trans (Nat.add_le_add_left (L.repairMarks_card offers a hSparse) _)

end JSP960.BookJointSurvival
