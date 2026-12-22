module

public import TrueFourCycleBirthColour
@[expose] public section

/-! The abstract first-extra colour classification holds on the actual
zero-extra chronological birth log of a planted, disabled triangle.
Two-colour and tetrahedral local supports are separated before
counting clocks or rare physical completions. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

def vertexColour {m : ℕ} (L : BirthLog m) (h0 : L.extra = ∅)
    (d : SeedTag L.seed) (x : ℕ) : Option (SeedTag L.seed) := by
  classical
  exact if x ∈ L.initial then none else if h : ∃ i, L.label i = x then
    some (edgeColour L h0 d (bornResource L (Classical.choose h) false)) else some d

theorem vertexColour_seed_iff {m : ℕ} (L : BirthLog m) (h0 : L.extra = ∅)
    (d : SeedTag L.seed) (x : ℕ) : x ∈ L.initial ↔ vertexColour L h0 d x = none := by
  classical
  unfold vertexColour
  by_cases h : x ∈ L.initial
  · simp [h]
  · simp only [h,ite_false,false_iff]
    split <;> simp

theorem vertexColour_at_birth {m : ℕ} (L : BirthLog m) (h0 : L.extra = ∅)
    (d : SeedTag L.seed) (i : Fin m) :
    vertexColour L h0 d (L.label i) = some (edgeColour L h0 d (bornResource L i false)) := by
  classical
  unfold vertexColour
  have hi : ∃ j, L.label j = L.label i := ⟨i,rfl⟩
  rw [ite_eq_right (birth_label_not_initial L i),dite_eq_left hi]
  have h := L.labelInj (Classical.choose_spec hi)
  rw [h]

theorem endpoint_enrolled_of_ordinary {m : ℕ} (L : BirthLog m) {e : Edge}
    (he : e ∈ L.ordinary) {x : ℕ} (hx : x ∈ edgeEnds e) : x ∈ L.enrolled := by
  have h := (Finset.mem_filter.mp (L.ordinaryWithin he)).2
  simp only [edgeEnds,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with h₁ | h₁
  · exact h₁.symm ▸ h.1
  · exact h₁.symm ▸ h.2

theorem enrolled_nonseed_born {m : ℕ} (L : BirthLog m) {x : ℕ}
    (hx : x ∈ L.enrolled) (hn : x ∉ L.initial) : ∃ i, L.label i = x := by
  rcases Finset.mem_union.mp hx with h | h
  · exact (hn h).elim
  · obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
    exact ⟨i,he⟩

theorem seedColour_ends_card {m : ℕ} (L : BirthLog m) (e : SeedTag L.seed) :
    (edgeEnds e.val).card = 2 := by
  have h := L.hostCanonical _ (Finset.mem_filter.mp (L.seedWithin e.prop)).1
  simp [edgeEnds,h.ne]

theorem seedColour_ends_injective {m : ℕ} (L : BirthLog m) :
    Function.Injective (fun e : SeedTag L.seed => edgeEnds e.val) := by
  intro a b he
  have ha := L.hostCanonical _ (Finset.mem_filter.mp (L.seedWithin a.prop)).1
  have hb := L.hostCanonical _ (Finset.mem_filter.mp (L.seedWithin b.prop)).1
  change edgeEnds a.val = edgeEnds b.val at he
  have h₁ : a.val.1 ∈ edgeEnds b.val := by rw [← he]; simp [edgeEnds]
  have h₂ : a.val.2 ∈ edgeEnds b.val := by rw [← he]; simp [edgeEnds]
  simp only [edgeEnds,Finset.mem_insert,Finset.mem_singleton] at h₁ h₂
  apply Subtype.ext
  apply Prod.ext
  · omega
  · omega

theorem ordinary_adjacency_colours {m : ℕ} (L : BirthLog m) (h0 : L.extra = ∅)
    (d : SeedTag L.seed) (x y : ℕ) (k : SeedTag L.seed)
    (he : edge x y ∈ L.ordinary) (hx : vertexColour L h0 d x = some k) :
    vertexColour L h0 d y = some k ∨
      vertexColour L h0 d y = none ∧ y ∈ edgeEnds k.val := by
  have hxe : x ∈ edgeEnds (edge x y) := by simp
  have hye : y ∈ edgeEnds (edge x y) := by simp
  have hxn : x ∉ L.initial := by
    intro h
    have hn := (vertexColour_seed_iff L h0 d x).mp h
    rw [hx] at hn
    contradiction
  obtain ⟨i,hi⟩ := enrolled_nonseed_born L (endpoint_enrolled_of_ordinary L he hxe) hxn
  have hxCol : edgeColour L h0 d (edge x y) = k := by
    have H := edgeColour_preserves_born_endpoint L h0 d _ he i (hi.symm ▸ hxe)
    have hi' := vertexColour_at_birth L h0 d i
    rw [hi,hx] at hi'
    exact H.trans (Option.some.inj hi').symm
  by_cases hy : y ∈ L.initial
  · refine Or.inr ⟨(vertexColour_seed_iff L h0 d y).mp hy,?_⟩
    exact hxCol ▸ edgeColour_preserves_initial_endpoint L h0 d _ he y hye hy
  · obtain ⟨j,hj⟩ := enrolled_nonseed_born L (endpoint_enrolled_of_ordinary L he hye) hy
    have H := edgeColour_preserves_born_endpoint L h0 d _ he j (hj.symm ▸ hye)
    have hj' := vertexColour_at_birth L h0 d j
    rw [hj,←H,hxCol] at hj'
    exact Or.inl hj'

/-- Every no-extra actual enrollment of a planted triangle has the
physical colours needed in the one-extra casebook, without any choice
of vertex ordering beyond the verified chronological parent ranks. -/
def actualOrdinaryColourGeometry {m : ℕ} (L : BirthLog m) (T : Offer)
    (h0 : L.extra = ∅) (hI : L.initial = faceVerts T) (hS : L.seed = faceEdges T)
    (d : SeedTag L.seed) : OrdinaryColourGeometry ℕ (SeedTag L.seed) where
  Adj x y := edge x y ∈ L.ordinary
  symm := ⟨fun x y h => by simpa [edge_comm y x] using h⟩
  seeds := L.initial
  colour := vertexColour L h0 d
  ends := fun a => edgeEnds a.val
  seed_none := vertexColour_seed_iff L h0 d
  ends_subset := fun a _ he => seed_endpoints_initial L a.prop he
  ends_card := seedColour_ends_card L
  ends_inj := seedColour_ends_injective L
  seed_complete := by
    intro a ha b hb hn
    apply Finset.mem_union_left
    rw [hS]
    exact edge_mem_faceEdges_iff.mpr ⟨hI ▸ ha,hI ▸ hb,hn⟩
  branch_rule := ordinary_adjacency_colours L h0 d

/-- Keep exactly the actually enrolled ordinary edges. This does not
truncate the chronological births or change their parents. Therefore
the geometry is usable after the first extra is revealed whenever the
retained birth pivots are all ordinary. -/
def BirthLog.ordinaryOnly {m : ℕ} (L : BirthLog m)
    (hP : ∀ i, pivotResource L i ∈ L.ordinary) : BirthLog m :=
  { L with
    host := L.ordinary
    hostCanonical := fun e he => L.hostCanonical e (Finset.mem_filter.mp (L.ordinaryWithin he)).1
    seedWithin := fun _ he =>
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ he,(Finset.mem_filter.mp (L.seedWithin he)).2⟩
    pivotInHost := hP
    birthsInHost := Finset.subset_union_right }

theorem ordinaryOnly_extra_empty {m : ℕ} (L : BirthLog m)
    (hP : ∀ i, pivotResource L i ∈ L.ordinary) :
    (BirthLog.ordinaryOnly L hP).extra = ∅ := by
  unfold BirthLog.extra
  change within L.enrolled L.ordinary \ L.ordinary = ∅
  apply Finset.sdiff_eq_empty_iff_subset.mpr
  exact Finset.filter_subset _ _

/-- One may now instantiate the first-extra adjacency classification
on any completed log whose earlier/retained birth pivots remain
ordinary. The extra itself is *not* a seed or an ordinary edge. -/
def actualOrdinaryCatalogueColourGeometry {m : ℕ} (L : BirthLog m) (T : Offer)
    (hP : ∀ i, pivotResource L i ∈ L.ordinary)
    (hI : L.initial = faceVerts T) (hS : L.seed = faceEdges T)
    (d : SeedTag L.seed) : OrdinaryColourGeometry ℕ (SeedTag L.seed) :=
  actualOrdinaryColourGeometry (BirthLog.ordinaryOnly L hP) T
    (ordinaryOnly_extra_empty L hP) hI hS d

theorem actualOrdinaryCatalogueColourGeometry_adj {m : ℕ} (L : BirthLog m) (T : Offer)
    (hP : ∀ i, pivotResource L i ∈ L.ordinary)
    (hI : L.initial = faceVerts T) (hS : L.seed = faceEdges T)
    (d : SeedTag L.seed) (x y : ℕ) :
    (actualOrdinaryCatalogueColourGeometry L T hP hI hS d).Adj x y ↔ edge x y ∈ L.ordinary :=
  Iff.rfl

end
end JSP960.TrueFourCycle
