module

public import TrueFourCycleFirstExtraGeometry
public import BookJointSurvivalOutsideForest
@[expose] public section

/-! The ordinary, zero-extra chronological birth log has a canonical
seed ancestry for every resource. An outside endpoint always inherits
the colour of its own birth; a seed endpoint remains an endpoint of
the ancestor seed edge. The two local facts make the first-extra colour
case split applicable to actual recorded births. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

def edgeEnds (e : Edge) : Finset ℕ := {e.1,e.2}

@[simp] theorem edgeEnds_edge (x y : ℕ) : edgeEnds (edge x y) = {x,y} := by
  rcases le_total x y with h | h
  · simp only [edge_of_le h,edgeEnds]
  · rw [edge_comm x y,edge_of_le h,edgeEnds]
    ext t
    simp [or_comm]

def bornResource {m : ℕ} (L : BirthLog m) (i : Fin m) (b : Bool) : Edge :=
  edge (L.label i) (L.parent i b)

def pivotResource {m : ℕ} (L : BirthLog m) (i : Fin m) : Edge :=
  edge (L.parent i false) (L.parent i true)

theorem bornResource_ordinary {m : ℕ} (L : BirthLog m) (i : Fin m) (b : Bool) :
    bornResource L i b ∈ L.ordinary :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,b),Finset.mem_univ _,rfl⟩)

theorem ordinary_is_seed_or_birth {m : ℕ} (L : BirthLog m) {e : Edge}
    (he : e ∈ L.ordinary) : e ∈ L.seed ∨ ∃ i b, e = bornResource L i b := by
  rcases Finset.mem_union.mp he with he | he
  · exact Or.inl he
  · obtain ⟨⟨i,b⟩,_,hr⟩ := Finset.mem_image.mp he
    exact Or.inr ⟨i,b,hr.symm⟩

theorem ordinary_equals_nodes {m : ℕ} (L : BirthLog m) (h0 : L.extra = ∅) :
    L.ordinary = L.asResourceForest.nodes := by
  have h := L.enrolled_partition
  rw [h0,Finset.union_empty] at h
  exact h

theorem pivotResource_ordinary {m : ℕ} (L : BirthLog m) (h0 : L.extra = ∅) (i : Fin m) :
    pivotResource L i ∈ L.ordinary := by
  rw [ordinary_equals_nodes L h0]
  exact L.asResourceForest.closed _
    (L.ordinaryWithin (bornResource_ordinary L i false)) _ (L.resourceParent_birth i false)

theorem seed_endpoints_initial {m : ℕ} (L : BirthLog m) {e : Edge} (he : e ∈ L.seed)
    {x : ℕ} (hx : x ∈ edgeEnds e) : x ∈ L.initial := by
  have h := (Finset.mem_filter.mp (L.seedWithin he)).2
  rcases Finset.mem_insert.mp hx with hE | hE
  · exact hE.symm ▸ h.1
  · have hE' := Finset.mem_singleton.mp hE
    exact hE'.symm ▸ h.2

theorem birth_label_not_initial {m : ℕ} (L : BirthLog m) (i : Fin m) :
    L.label i ∉ L.initial := fun hi =>
  (L.freshRank i).ne' (L.initRank _ hi)

theorem seed_resource_parent_none {m : ℕ} (L : BirthLog m) {e : Edge}
    (he : e ∈ L.seed) : L.resourceParent e = none := by
  classical
  have h : ¬ ∃ p : Fin m × Bool, edge (L.label p.1) (L.parent p.1 p.2) = e := by
    rintro ⟨⟨i,b⟩,rfl⟩
    apply birth_label_not_initial L i
    exact seed_endpoints_initial L he (by simp)
  simp [BirthLog.resourceParent,h]

def SeedAncestor {m : ℕ} (L : BirthLog m) (e a : Edge) : Prop :=
  a ∈ L.seed ∧ Relation.ReflTransGen (L.asResourceForest.upOutside ∅) e a

theorem seedAncestors_unique {m : ℕ} (L : BirthLog m) {e a b : Edge}
    (ha : SeedAncestor L e a) (hb : SeedAncestor L e b) : a = b := by
  have hSeed (c : Edge) (hc : c ∈ L.seed) : L.asResourceForest.outsideRoot ∅ c := by
    refine ⟨L.ordinaryWithin (Finset.mem_union_left _ hc),Finset.not_mem_empty _,?_⟩
    intro d hd
    have hNone := seed_resource_parent_none L hc
    have hSome := hd.2.2.2.2
    change L.resourceParent c = some d at hSome
    rw [hNone] at hSome
    contradiction
  exact L.asResourceForest.outside_root_unique_path ∅ (hSeed a ha.1) (hSeed b hb.1) ha.2 hb.2

theorem seedAncestor_exists {m : ℕ} (L : BirthLog m) (h0 : L.extra = ∅)
    {e : Edge} (he : e ∈ L.ordinary) : ∃ a, SeedAncestor L e a := by
  have h' := L.ordinaryWithin he
  obtain ⟨a,ha,hBasin⟩ := L.asResourceForest.outside_root_exists ∅ e h' (Finset.not_mem_empty _)
  have ha' : a ∈ L.ordinary := by
    rw [ordinary_equals_nodes L h0]
    exact ha.1
  exact ⟨a,by
    rcases ordinary_is_seed_or_birth L ha' with h | ⟨i,b,rfl⟩
    · exact h
    · exfalso
      apply ha.2.2 (pivotResource L i)
      exact ⟨ha.1, L.ordinaryWithin (pivotResource_ordinary L h0 i),
        Finset.not_mem_empty _,Finset.not_mem_empty _,L.resourceParent_birth i b⟩,
    hBasin.2.2⟩

def edgeColour {m : ℕ} (L : BirthLog m) (h0 : L.extra = ∅) (d : SeedTag L.seed)
    (e : Edge) : SeedTag L.seed := by
  classical
  exact if he : e ∈ L.ordinary then ⟨Classical.choose (seedAncestor_exists L h0 he),
    (Classical.choose_spec (seedAncestor_exists L h0 he)).1⟩ else d

theorem edgeColour_ancestor {m : ℕ} (L : BirthLog m) (h0 : L.extra = ∅)
    (d : SeedTag L.seed) {e : Edge} (he : e ∈ L.ordinary) :
    SeedAncestor L e (edgeColour L h0 d e).val := by
  unfold edgeColour
  rw [dif_pos he]
  exact Classical.choose_spec (seedAncestor_exists L h0 he)

theorem edgeColour_seed {m : ℕ} (L : BirthLog m) (h0 : L.extra = ∅)
    (d : SeedTag L.seed) {e : Edge} (he : e ∈ L.seed) :
    (edgeColour L h0 d e).val = e :=
  seedAncestors_unique L (edgeColour_ancestor L h0 d (Finset.mem_union_left _ he))
    ⟨he,Relation.ReflTransGen.refl⟩

theorem edgeColour_born_parent {m : ℕ} (L : BirthLog m) (h0 : L.extra = ∅)
    (d : SeedTag L.seed) (i : Fin m) (b : Bool) :
    edgeColour L h0 d (bornResource L i b) = edgeColour L h0 d (pivotResource L i) := by
  apply Subtype.ext
  refine seedAncestors_unique L (edgeColour_ancestor L h0 d (bornResource_ordinary L i b)) ?_
  have hh := edgeColour_ancestor L h0 d (pivotResource_ordinary L h0 i)
  exact ⟨hh.1,hh.2.head ⟨L.ordinaryWithin (bornResource_ordinary L i b),
    L.ordinaryWithin (pivotResource_ordinary L h0 i),Finset.not_mem_empty _,
    Finset.not_mem_empty _,L.resourceParent_birth i b⟩⟩

theorem pivot_rank_lt {m : ℕ} (L : BirthLog m) (i : Fin m) (b : Bool) :
    L.resourceRank (pivotResource L i) < L.resourceRank (bornResource L i b) :=
  L.asResourceForest.depth_strict _ (L.ordinaryWithin (bornResource_ordinary L i b)) _
    (L.resourceParent_birth i b)

/-- A seed endpoint of any ordinary resource is an endpoint of its
ancestor seed edge. -/
theorem edgeColour_preserves_initial_endpoint {m : ℕ} (L : BirthLog m)
    (h0 : L.extra = ∅) (d : SeedTag L.seed) (e : Edge) (he : e ∈ L.ordinary)
    (x : ℕ) (hx : x ∈ edgeEnds e) (hi : x ∈ L.initial) :
    x ∈ edgeEnds (edgeColour L h0 d e).val := by
  induction e using (measure L.resourceRank).wf.induction with
  | h e ih =>
    rcases ordinary_is_seed_or_birth L he with hs | ⟨i,b,rfl⟩
    · simpa only [edgeColour_seed L h0 d hs] using hx
    · have hx' : x = L.label i ∨ x = L.parent i b := by
        simpa only [bornResource,edgeEnds_edge,Finset.mem_insert,Finset.mem_singleton] using hx
      have hp : x ∈ edgeEnds (pivotResource L i) := by
        rcases hx' with hs | hs
        · exact (birth_label_not_initial L i (hs ▸ hi)).elim
        · subst x
          cases b <;> simp [pivotResource]
      rw [edgeColour_born_parent L h0 d i b]
      exact ih _ (pivot_rank_lt L i b) (pivotResource_ordinary L h0 i) hp

/-- Any ordinary edge incident to a born endpoint has the same
ancestor-seed colour as that endpoint's own birth edges. -/
theorem edgeColour_preserves_born_endpoint {m : ℕ} (L : BirthLog m)
    (h0 : L.extra = ∅) (d : SeedTag L.seed) (e : Edge) (he : e ∈ L.ordinary)
    (i : Fin m) (hx : L.label i ∈ edgeEnds e) :
    edgeColour L h0 d e = edgeColour L h0 d (bornResource L i false) := by
  induction e using (measure L.resourceRank).wf.induction with
  | h e ih =>
    rcases ordinary_is_seed_or_birth L he with hs | ⟨j,b,rfl⟩
    · exact (birth_label_not_initial L i (seed_endpoints_initial L hs hx)).elim
    · have hx' : L.label i = L.label j ∨ L.label i = L.parent j b := by
        simpa only [bornResource,edgeEnds_edge,Finset.mem_insert,Finset.mem_singleton] using hx
      rcases hx' with hs | hs
      · have heq := L.labelInj hs
        subst j
        rw [edgeColour_born_parent L h0 d i b,edgeColour_born_parent L h0 d i false]
      · rw [edgeColour_born_parent L h0 d j b]
        apply ih _ (pivot_rank_lt L j b) (pivotResource_ordinary L h0 j)
        rw [hs]
        cases b <;> simp [pivotResource]

end
end JSP960.TrueFourCycle
