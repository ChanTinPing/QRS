module

public import TrueFourCycleNativeTerminalGeometry
@[expose] public section

/-! Geometry of an induced four-vertex seed. On a declared
tetrahedron any eligible row meeting two named edges is a named
face; all other rows are enabled by the seed-wedge rule. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival
noncomputable section

def tetraNamedSeed (V : Finset ℕ) : Finset Edge :=
  V.offDiag.filter (fun e => e.1<e.2)

theorem mem_tetraNamedSeed {V : Finset ℕ} {e : Edge} :
    e∈tetraNamedSeed V ↔ e.1∈V ∧ e.2∈V ∧ e.1<e.2 := by
  simp only [tetraNamedSeed,Finset.mem_filter,Finset.mem_offDiag]
  exact ⟨fun h=>⟨h.1.1,h.1.2.1,h.2⟩,fun h=>⟨⟨h.1,h.2.1,ne_of_lt h.2.2⟩,h.2.2⟩⟩

theorem twice_tetraNamedSeed_card (V : Finset ℕ) :
    2*(tetraNamedSeed V).card=V.card*V.card-V.card := by
  classical
  let W := tetraNamedSeed V
  let S : Edge ↪ Edge := ⟨Prod.swap, Prod.swap_injective⟩
  have hUnion : W∪W.map S=V.offDiag := by
    ext e
    rcases e with ⟨a,b⟩
    have hp : (a,b)∈W.map S ↔ (b,a)∈W := by
      constructor
      · rintro h
        rcases Finset.mem_map.mp h with ⟨⟨u,v⟩,hu,he⟩
        change (v,u)=(a,b) at he
        simp only [Prod.mk.injEq] at he
        simpa only [he.1,he.2] using hu
      · intro h
        exact Finset.mem_map.mpr ⟨(b,a),h,rfl⟩
    rw [Finset.mem_union,hp,Finset.mem_offDiag]
    change (_∈tetraNamedSeed V∨_∈tetraNamedSeed V)↔_
    simp only [mem_tetraNamedSeed]
    constructor
    · rintro (h|h)
      · exact ⟨h.1,h.2.1,ne_of_lt h.2.2⟩
      · exact ⟨h.2.1,h.1,ne_of_gt h.2.2⟩
    · rintro ⟨ha,hb,hab⟩
      rcases lt_or_gt_of_ne hab with h|h
      · exact Or.inl ⟨ha,hb,h⟩
      · exact Or.inr ⟨hb,ha,h⟩
  have hDis : Disjoint W (W.map S) := by
    apply Finset.disjoint_left.mpr
    intro e he hmem
    obtain ⟨f,hf,h⟩ := Finset.mem_map.mp hmem
    subst e
    have h₁ := (mem_tetraNamedSeed.mp he).2.2
    have h₂ := (mem_tetraNamedSeed.mp hf).2.2
    change f.2<f.1 at h₁
    omega
  rw [←Finset.offDiag_card,←hUnion,Finset.card_union_of_disjoint hDis,Finset.card_map]
  change 2*W.card=W.card+W.card
  omega

theorem tetraNamedSeed_card (V : Finset ℕ) (hV : V.card=4) : (tetraNamedSeed V).card=6 := by
  have h := twice_tetraNamedSeed_card V
  rw [hV] at h
  omega

theorem tetraNamedSeed_sparse (V : Finset ℕ) (hV : V.card≤4) (U : Finset ℕ) :
    (within U (tetraNamedSeed V)).card≤2*U.card := by
  have hEq : within U (tetraNamedSeed V)=tetraNamedSeed (U∩V) := by
    ext e
    simp only [within,Finset.mem_filter,mem_tetraNamedSeed,Finset.mem_inter]
    aesop
  rw [hEq]
  have h := twice_tetraNamedSeed_card (U∩V)
  have h₀ : (U∩V).card≤4 := (Finset.card_le_card Finset.inter_subset_right).trans hV
  have h₁ : (U∩V).card≤U.card := Finset.card_le_card Finset.inter_subset_left
  interval_cases h₂ : (U∩V).card <;> omega

theorem tetraNamedSeed_induced {V : Finset ℕ} {g : Graph}
    (hCan : ∀ e∈g.toFinset,e.1<e.2) (hComplete : tetraNamedSeed V⊆g.toFinset) :
    within V g.toFinset=tetraNamedSeed V := by
  ext e
  simp only [within,Finset.mem_filter,mem_tetraNamedSeed]
  constructor
  · exact fun h=>⟨h.2.1,h.2.2,hCan _ h.1⟩
  · intro h
    exact ⟨hComplete (mem_tetraNamedSeed.mpr h),h.1,h.2.1⟩

theorem two_distinct_face_edges_cover_vertices {T : Offer} {e f : Edge}
    (he : e∈faceEdges T) (hf : f∈faceEdges T) (hNe : e≠f) :
    faceVerts T=({e.1,e.2,f.1,f.2}:Finset ℕ) := by
  rw [mem_faceEdges,Offer.edges] at he hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he hf
  rcases he with rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl <;>
    try exact (hNe rfl).elim
  all_goals (ext v; simp [faceVerts])
  all_goals tauto

theorem tetraNamedSeed_kinds {V : Finset ℕ} (T : Offer) :
    enabled (tetraNamedSeed V) T=true∨faceEdges T⊆tetraNamedSeed V := by
  classical
  by_cases h : enabled (tetraNamedSeed V) T=true
  · exact Or.inl h
  · right
    have h₂ : 1<(faceEdges T∩tetraNamedSeed V).card := by
      simp only [enabled,decide_eq_true_eq,not_lt] at h
      omega
    obtain ⟨e,he,f,hf,hef⟩ := Finset.one_lt_card.mp h₂
    have heV := mem_tetraNamedSeed.mp (Finset.mem_inter.mp he).2
    have hfV := mem_tetraNamedSeed.mp (Finset.mem_inter.mp hf).2
    have hT : faceVerts T⊆V := by
      rw [two_distinct_face_edges_cover_vertices (Finset.mem_inter.mp he).1
        (Finset.mem_inter.mp hf).1 hef]
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl
      exacts [heV.1,heV.2.1,hfV.1,hfV.2.1]
    intro k hk
    have hkV := face_edge_endpoints hk
    have hklt : k.1<k.2 := by
      rw [mem_faceEdges,Offer.edges] at hk
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl|rfl
      exacts [T.ab,T.bc,T.ab.trans T.bc]
    exact mem_tetraNamedSeed.mpr ⟨hT hkV.1,hT hkV.2,hklt⟩

end
end JSP960.TrueFourCycle
