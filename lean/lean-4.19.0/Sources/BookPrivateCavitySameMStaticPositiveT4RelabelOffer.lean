module

public import BookPrivateCavitySameMStaticPositiveT4Relabel
public import BookPrivateCavityPhysicalComplete
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival Finset
noncomputable section

def t4RelabelOffer (σ : Equiv.Perm ℕ) (t : Offer) : Offer :=
  (physical_offer_on_three (σ t.a) (σ t.b) (σ t.c)
    (σ.injective.ne t.ab.ne) (σ.injective.ne (t.ab.trans t.bc).ne)
    (σ.injective.ne t.bc.ne)).choose

theorem t4_relabel_offer_vertices (σ : Equiv.Perm ℕ) (t : Offer) :
    faceVerts (t4RelabelOffer σ t)=(faceVerts t).map σ.toEmbedding := by
  classical
  unfold t4RelabelOffer
  rw [(physical_offer_on_three (σ t.a) (σ t.b) (σ t.c)
    (σ.injective.ne t.ab.ne) (σ.injective.ne (t.ab.trans t.bc).ne)
    (σ.injective.ne t.bc.ne)).choose_spec.1]
  simp [faceVerts]

def t4RelabelOfferEquiv (σ : Equiv.Perm ℕ) : Offer ≃ Offer where
  toFun := t4RelabelOffer σ
  invFun := t4RelabelOffer σ.symm
  left_inv t := by
    apply offer_eq_of_verts_eq
    rw [t4_relabel_offer_vertices,t4_relabel_offer_vertices,Finset.map_map]
    simp
  right_inv t := by
    apply offer_eq_of_verts_eq
    rw [t4_relabel_offer_vertices,t4_relabel_offer_vertices,Finset.map_map]
    simp

theorem t4_relabel_offer_edge (σ : Equiv.Perm ℕ) (t : Offer) (x y : ℕ) :
    edge (σ x) (σ y) ∈ faceEdges (t4RelabelOffer σ t) ↔ edge x y∈faceEdges t := by
  rw [edge_mem_faceEdges_iff,edge_mem_faceEdges_iff,t4_relabel_offer_vertices]
  simp

theorem t4_relabel_offer_complete (n : ℕ) (σ : Equiv.Perm ℕ)
    (hσ : ∀ x,x<n ↔ σ x<n) (t : Offer) :
    t4RelabelOffer σ t ∈ physicalCompleteOffers n ↔ t ∈ physicalCompleteOffers n := by
  rw [mem_physicalCompleteOffers,mem_physicalCompleteOffers,t4_relabel_offer_vertices]
  constructor
  · intro h x hx
    exact mem_range.mpr ((hσ x).mpr (mem_range.mp (h (mem_map.mpr ⟨x,hx,rfl⟩))))
  · intro h x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact mem_range.mpr ((hσ y).mp (mem_range.mp (h hy)))
end
end JSP960.BookPrivateCavity.SameM
