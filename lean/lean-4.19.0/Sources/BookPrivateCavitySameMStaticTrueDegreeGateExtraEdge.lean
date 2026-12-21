module

public import BookPrivateCavitySameMStaticTrueDegreeGatePositiveLift
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_paint_comm_canonical (φ : ℕ→ℕ) (x y : ℕ) :
    degreeGatePaintEdge φ (canonicalEdge x y)=canonicalEdge (φ x) (φ y) := by
  rcases le_total x y with h|h
  · simp [degreeGatePaintEdge,canonicalEdge,min_eq_left h,max_eq_right h]
  · simp [degreeGatePaintEdge,canonicalEdge,min_eq_right h,max_eq_left h,min_comm,max_comm]

theorem degree_gate_three_offer_exists (x y z : ℕ) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    ∃ q : Offer,q.edges.toFinset={canonicalEdge x y,canonicalEdge y z,canonicalEdge x z} := by
  rcases lt_or_gt_of_ne hxy with hxy|hyx
  · rcases lt_or_gt_of_ne hyz with hyz|hzy
    · exact ⟨⟨x,y,z,hxy,hyz⟩,by simp [canonicalEdge,Offer.edges,min_eq_left hxy.le,max_eq_right hxy.le,
        min_eq_left hyz.le,max_eq_right hyz.le,min_eq_left (hxy.trans hyz).le,max_eq_right (hxy.trans hyz).le]⟩
    · rcases lt_or_gt_of_ne hxz with hxz|hzx
      · exact ⟨⟨x,z,y,hxz,hzy⟩,by simp [canonicalEdge,Offer.edges,min_eq_left hxy.le,max_eq_right hxy.le,
          min_eq_right hzy.le,max_eq_left hzy.le,min_eq_left hxz.le,max_eq_right hxz.le]; ext i; simp only [mem_insert,mem_singleton]; tauto⟩
      · exact ⟨⟨z,x,y,hzx,hxy⟩,by simp [canonicalEdge,Offer.edges,min_eq_left hxy.le,max_eq_right hxy.le,
          min_eq_right hzy.le,max_eq_left hzy.le,min_eq_right hzx.le,max_eq_left hzx.le]; ext i; simp only [mem_insert,mem_singleton]; tauto⟩
  · rcases lt_or_gt_of_ne hxz with hxz|hzx
    · exact ⟨⟨y,x,z,hyx,hxz⟩,by simp [canonicalEdge,Offer.edges,min_eq_right hyx.le,max_eq_left hyx.le,
        min_eq_left (hyx.trans hxz).le,max_eq_right (hyx.trans hxz).le,
        min_eq_left hxz.le,max_eq_right hxz.le]; ext i; simp only [mem_insert,mem_singleton]; tauto⟩
    · rcases lt_or_gt_of_ne hyz with hyz|hzy
      · exact ⟨⟨y,z,x,hyz,hzx⟩,by simp [canonicalEdge,Offer.edges,min_eq_right hyx.le,max_eq_left hyx.le,
          min_eq_left hyz.le,max_eq_right hyz.le,min_eq_right hzx.le,max_eq_left hzx.le]; ext i; simp only [mem_insert,mem_singleton]; tauto⟩
      · exact ⟨⟨z,y,x,hzy,hyx⟩,by simp [canonicalEdge,Offer.edges,min_eq_right hyx.le,max_eq_left hyx.le,
          min_eq_right hzy.le,max_eq_left hzy.le,min_eq_right hzx.le,max_eq_left hzx.le]; ext i; simp only [mem_insert,mem_singleton]; tauto⟩

theorem degree_gate_paint_injective_on_edges (F : Finset Edge) (φ : ℕ→ℕ)
    (hi : Set.InjOn φ ↑(degreeGateEdgeVertices F)) (hOrd : ∀ e∈F,e.1<e.2) :
    Set.InjOn (degreeGatePaintEdge φ) ↑F := by
  intro r hr q hq h
  have hV (s : Edge) (hs : s∈F) : s.1∈degreeGateEdgeVertices F ∧ s.2∈degreeGateEdgeVertices F :=
    ⟨mem_biUnion.mpr ⟨s,hs,by simp⟩,mem_biUnion.mpr ⟨s,hs,by simp⟩⟩
  rcases degree_gate_canonical_pair_cases (φ r.1) (φ r.2) (φ q.1) (φ q.2) h with H|H
  · exact Prod.ext (hi (hV r hr).1 (hV q hq).1 H.1) (hi (hV r hr).2 (hV q hq).2 H.2)
  · have H1 := hi (hV r hr).1 (hV q hq).2 H.1
    have H2 := hi (hV r hr).2 (hV q hq).1 H.2
    have hA := hOrd r hr
    have hB := hOrd q hq
    omega

theorem degree_gate_pullback_physical_triangle (F : Finset Edge) (φ : ℕ→ℕ)
    (hi : Set.InjOn φ ↑(degreeGateEdgeVertices F)) (hOrd : ∀ e∈F,e.1<e.2)
    (τ : Offer) (h : τ.edges.toFinset⊆F.image (degreeGatePaintEdge φ)) :
    ∃ q : Offer,q.edges.toFinset⊆F ∧ q.edges.toFinset.image (degreeGatePaintEdge φ)=τ.edges.toFinset := by
  have hAB : canonicalEdge τ.a τ.b∈F.image (degreeGatePaintEdge φ) := by
    apply h
    simp [canonicalEdge,min_eq_left τ.ab.le,max_eq_right τ.ab.le,Offer.edges]
  have hBC : canonicalEdge τ.b τ.c∈F.image (degreeGatePaintEdge φ) := by
    apply h
    simp [canonicalEdge,min_eq_left τ.bc.le,max_eq_right τ.bc.le,Offer.edges]
  have hAC : canonicalEdge τ.a τ.c∈F.image (degreeGatePaintEdge φ) := by
    apply h
    simp [canonicalEdge,min_eq_left (τ.ab.trans τ.bc).le,max_eq_right (τ.ab.trans τ.bc).le,Offer.edges]
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := degree_gate_paint_image_vertex F φ τ.a τ.b hAB
  obtain ⟨_,⟨z,hz,hz'⟩⟩ := degree_gate_paint_image_vertex F φ τ.b τ.c hBC
  have hxy : x≠y := fun eq=>τ.ab.ne (hx'.symm.trans ((congrArg φ eq).trans hy'))
  have hyz : y≠z := fun eq=>τ.bc.ne (hy'.symm.trans ((congrArg φ eq).trans hz'))
  have hxz : x≠z := fun eq=>(τ.ab.trans τ.bc).ne (hx'.symm.trans ((congrArg φ eq).trans hz'))
  obtain ⟨q,hq⟩ := degree_gate_three_offer_exists x y z hxy hxz hyz
  refine ⟨q,?_,?_⟩
  · rw [hq]
    intro e he
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact degree_gate_paint_edge_lift F φ hi hOrd x y hx hy (by simpa only [hx',hy'] using hAB)
    · exact degree_gate_paint_edge_lift F φ hi hOrd y z hy hz (by simpa only [hy',hz'] using hBC)
    · exact degree_gate_paint_edge_lift F φ hi hOrd x z hx hz (by simpa only [hx',hz'] using hAC)
  · rw [hq]
    simp only [image_insert,image_singleton,degree_gate_paint_comm_canonical,hx',hy',hz']
    simp only [canonicalEdge,min_eq_left τ.ab.le,max_eq_right τ.ab.le,min_eq_left τ.bc.le,max_eq_right τ.bc.le,
      min_eq_left (τ.ab.trans τ.bc).le,max_eq_right (τ.ab.trans τ.bc).le,
      Offer.edges,List.toFinset_cons,List.toFinset_nil,insert_empty_eq]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
