module

public import BookPrivateCavityWheelCombinatorics
public import BookSingleSurvivalAllPairPool
public import TrueFourCycleLongInjectiveRawWordLayers
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical
noncomputable section

/-- A physical link adjacency determines exactly one actual sorted
offer on the anchored triple. There is no extra choice of seam type. -/
theorem longInjective_physical_seam_iff
    (n : ℕ) (G : Graph) (u x y : ℕ)
    (hu : u<n) (hx : x<n) (hy : y<n) (hux : u≠x) (huy : u≠y) (hxy : x≠y)
    (hL : edge u x∈G) (hR : edge u y∈G) :
    edge x y∈G ↔
      ∃! t : Offer, t∈liveProposals (physicalCompleteOffers n) G ∧
        faceVerts t={u,x,y} := by
  constructor
  · intro hClose
    obtain ⟨t,hV,hE⟩ := physical_offer_on_three u x y hux huy hxy
    have hT : t∈physicalCompleteOffers n := by
      apply mem_physicalCompleteOffers.mpr
      rw [hV]
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      exacts [mem_range.mpr hu,mem_range.mpr hx,mem_range.mpr hy]
    have hEdge (e : Edge) (he : e∈t.edges) : e∈G := by
      have he' : e∈faceEdges t := by simpa only [faceEdges,List.mem_toFinset] using he
      rw [hE] at he'
      simp only [Finset.mem_insert,Finset.mem_singleton] at he'
      rcases he' with rfl|rfl|rfl
      exacts [hL,hR,hClose]
    have ht : Eligible G t :=
      ⟨hEdge _ (by simp [Offer.edges]),hEdge _ (by simp [Offer.edges]),hEdge _ (by simp [Offer.edges])⟩
    exact ⟨t,⟨Finset.mem_filter.mpr ⟨hT,ht⟩,hV⟩,
      fun q hq=>offer_eq_of_verts_eq (hq.2.trans hV.symm)⟩
  · rintro ⟨t,⟨ht,hV⟩,_⟩
    have hE := JSP960.BookSingleSurvival.AllPairPool.face_edges_three t u x y hux
      huy.symm hxy.symm hV
    have hRim : edge x y∈faceEdges t := by rw [hE];simp
    have hRim' : edge x y∈t.edges := by simpa only [faceEdges,List.mem_toFinset] using hRim
    obtain ⟨h₁,h₂,h₃⟩ := (Finset.mem_filter.mp ht).2
    simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at hRim'
    rcases hRim' with h|h|h
    exacts [h.symm ▸ h₁,h.symm ▸ h₂,h.symm ▸ h₃]

/-- Once the parent is omitted, a path move along two live spokes
gives a true listed successor with the new spoke as retained child. -/
theorem longInjective_physical_seam_step
    (n : ℕ) (G : Graph) (u x y : ℕ) (t : Offer) (p : Option Offer)
    (hux : u≠x) (huy : u≠y) (hxy : x≠y)
    (hT : t∈liveProposals (physicalCompleteOffers n) G)
    (hV : faceVerts t={u,x,y}) (hParent : some t≠p) :
    t∈degreeGateFirstOffers (liveProposals (physicalCompleteOffers n) G) (edge u x) p ∧
      edge u y∈degreeGateFirstChildren (edge u x) t := by
  have hE := JSP960.BookSingleSurvival.AllPairPool.face_edges_three t u x y
    hux huy.symm hxy.symm hV
  have hLeft : edge u x∈faceEdges t := by rw [hE];simp
  have hRight : edge u y∈faceEdges t := by rw [hE];simp
  have hNe : edge u y≠edge u x := by
    intro he
    rcases edge_eq_iff.mp he with h|h
    · exact hxy h.2.symm
    · exact hux h.1
  exact ⟨Finset.mem_filter.mpr ⟨hT,hParent,by
      simpa only [faceEdges,List.mem_toFinset] using hLeft⟩,
    Finset.mem_erase.mpr ⟨hNe,by simpa only [faceEdges] using hRight⟩⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
