module

public import TrueFourCycleOutsideAttachment
public import TrueFourCycleFirstExtraOffers
@[expose] public section

/-! Match the actual labellings of ordinary and cross-colour offers
to the link-arm geometry. The planted seed face is never a legal link
step. At an outside/outside first extra the join fixes its anchor and
the unique possible two-colour core arms. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

private theorem three_verts_recover {U : Offer} {v x y : ℕ}
    (hv : v ∈ faceVerts U) (hx : x ∈ faceVerts U) (hy : y ∈ faceVerts U)
    (hxv : x ≠ v) (hyv : y ≠ v) (hxy : x ≠ y) :
    faceVerts U = {v,x,y} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  · rw [faceVerts_card]
    simp [hxv.symm,hyv.symm,hxy]

theorem ordinary_enabled_offer_gives_initial_anchor_link {m : ℕ} (L : BirthLog m)
    {T U : Offer} (hS : L.seed = faceEdges T) (hne : U ≠ T)
    {v x y : ℕ} (hv : v ∈ faceVerts T)
    (hAv : edge v x ∈ faceEdges U) (hBv : edge v y ∈ faceEdges U)
    (hxy : x ≠ y) (hOrd : faceEdges U ⊆ L.ordinary) :
    ordinaryAnchorLink L.asEnrollment v x y := by
  have hA := edge_mem_faceEdges_iff.mp hAv
  have hB := edge_mem_faceEdges_iff.mp hBv
  have hEdge := edge_mem_faceEdges_iff.mpr ⟨hA.2.1,hB.2.1,hxy⟩
  refine ⟨hA.2.2.symm,hB.2.2.symm,hxy,hOrd hAv,hOrd hBv,hOrd hEdge,?_⟩
  intro hs
  have hXY := edge_mem_faceEdges_iff.mp (show edge x y ∈ faceEdges T from hS ▸ hs)
  apply hne
  exact offer_eq_of_verts_eq ((three_verts_recover hA.1 hA.2.1 hB.2.1 hA.2.2.symm hB.2.2.symm hxy).trans
    (three_verts_recover hv hXY.1 hXY.2.1 hA.2.2.symm hB.2.2.symm hxy).symm)

/-- The anchor of a real cross-colour first extra is an initial
endpoint of both seed resources; the two actual ordinary incident
resources are exactly its two spokes into those colours. -/
theorem actual_cross_extra_has_shared_initial_anchor {m : ℕ} (L : BirthLog m) (T : Offer)
    (hP : ∀ i, pivotResource L i ∈ L.ordinary)
    (hI : L.initial = faceVerts T) (hS : L.seed = faceEdges T)
    (d : SeedTag L.seed) {x y : ℕ} {k j : SeedTag L.seed} (hxne : x ≠ y) (hkj : k ≠ j)
    (hx : (actualOrdinaryCatalogueColourGeometry L T hP hI hS d).colour x = some k)
    (hy : (actualOrdinaryCatalogueColourGeometry L T hP hI hS d).colour y = some j)
    {U : Offer} (hU : edge x y ∈ faceEdges U)
    (hSUP : faceEdges U ⊆ insert (edge x y) L.ordinary) :
    ∃ v, v ∈ L.initial ∧ edge x v ∈ L.ordinary ∧ edge y v ∈ L.ordinary ∧
      v ∈ edgeEnds k.val ∧ v ∈ edgeEnds j.val ∧ faceVerts U = {x,y,v} := by
  let G := actualOrdinaryCatalogueColourGeometry L T hP hI hS d
  obtain ⟨v,_,_,hVerts,hX,hY⟩ := extra_offer_has_ordinary_common_tip L hxne hU hSUP
  obtain ⟨hN,hk,hj⟩ := G.cross_colours_common_neighbour hx hy hkj hX hY
  exact ⟨v,(G.seed_none _).mpr hN,hX,hY,hk,hj,hVerts⟩

end
end JSP960.TrueFourCycle

