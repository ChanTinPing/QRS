module

public import TrueFourCycleFirstExtraBirthPivots
@[expose] public section

/-! Translate common-neighbor counting back from the ordinary coloured
host to actual physical auxiliary offer types at one extra. Distinct
offer types correspond to distinct extra-closing labels. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

private theorem existing_offer_third_vertex {T : Offer} {x y : ℕ}
    (hxy : x ≠ y) (he : edge x y ∈ faceEdges T) :
    ∃ z, z ≠ x ∧ z ≠ y ∧ faceVerts T = {x,y,z} := by
  have h := edge_mem_faceEdges_iff.mp he
  have hCard : ({x,y} : Finset ℕ).card < (faceVerts T).card := by
    rw [faceVerts_card]
    simp [hxy]
  have hEx : ∃ z ∈ faceVerts T, z ∉ ({x,y} : Finset ℕ) := by
    by_contra hn
    have hs : faceVerts T ⊆ ({x,y} : Finset ℕ) := by
      intro z hz
      by_contra hn'
      exact hn ⟨z,hz,hn'⟩
    exact (not_le_of_gt hCard) (Finset.card_le_card hs)
  obtain ⟨z,hz,hNot⟩ := hEx
  have hzx : z ≠ x := fun e => hNot (by simp [e])
  have hzy : z ≠ y := fun e => hNot (by simp [e])
  refine ⟨z,hzx,hzy,(Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact hz
  · rw [faceVerts_card]
    simp [hxy,hzx,hzy,Ne.symm hzx,Ne.symm hzy]

/-- If every edge of a physical candidate is either ordinary or the
one designated extra, its other two adjacencies are ordinary. -/
theorem extra_offer_has_ordinary_common_tip {m : ℕ} (L : BirthLog m)
    {U : Offer} {x y : ℕ} (hxy : x ≠ y)
    (hQ : edge x y ∈ faceEdges U)
    (hSupport : faceEdges U ⊆ insert (edge x y) L.ordinary) :
    ∃ z, z ≠ x ∧ z ≠ y ∧ faceVerts U = {x,y,z} ∧
      edge x z ∈ L.ordinary ∧ edge y z ∈ L.ordinary := by
  obtain ⟨z,hzx,hzy,hF⟩ := existing_offer_third_vertex hxy hQ
  refine ⟨z,hzx,hzy,hF,?_,?_⟩
  · have h₁ : edge x z ∈ faceEdges U :=
      edge_mem_faceEdges_iff.mpr ⟨by simp [hF],by simp [hF],hzx.symm⟩
    rcases Finset.mem_insert.mp (hSupport h₁) with he | he
    · rcases edge_eq_iff.mp he with h | h
      · exact (hzy h.2).elim
      · exact (hxy h.1).elim
    · exact he
  · have h₁ : edge y z ∈ faceEdges U :=
      edge_mem_faceEdges_iff.mpr ⟨by simp [hF],by simp [hF],hzy.symm⟩
    rcases Finset.mem_insert.mp (hSupport h₁) with he | he
    · rcases edge_eq_iff.mp he with h | h
      · exact (hxy h.1.symm).elim
      · exact (hzx h.2).elim
    · exact he

/-- The actual one-extra cross-colour part can generate at most one
ordinary-supported physical triangle type. Coincident endpoints do
not produce separate copies of the same chronological type. -/
theorem real_cross_colour_extra_unique_offer {m : ℕ} (L : BirthLog m) (T : Offer)
    (hP : ∀ i, pivotResource L i ∈ L.ordinary)
    (hI : L.initial = faceVerts T) (hS : L.seed = faceEdges T)
    (d : SeedTag L.seed) {x y : ℕ} {k j : SeedTag L.seed}
    (hxy : x ≠ y) (hkj : k ≠ j)
    (hx : (actualOrdinaryCatalogueColourGeometry L T hP hI hS d).colour x = some k)
    (hy : (actualOrdinaryCatalogueColourGeometry L T hP hI hS d).colour y = some j)
    {U V : Offer} (hU : edge x y ∈ faceEdges U) (hV : edge x y ∈ faceEdges V)
    (hSUP : faceEdges U ⊆ insert (edge x y) L.ordinary)
    (hSVP : faceEdges V ⊆ insert (edge x y) L.ordinary) :
    U = V := by
  let G := actualOrdinaryCatalogueColourGeometry L T hP hI hS d
  obtain ⟨z,_,_,hzV,hzX,hzY⟩ := extra_offer_has_ordinary_common_tip L hxy hU hSUP
  obtain ⟨w,_,_,hwV,hwX,hwY⟩ := extra_offer_has_ordinary_common_tip L hxy hV hSVP
  have hCount : ({z,w} : Finset ℕ).card ≤ 1 :=
    G.cross_colours_candidate_count hx hy hkj {z,w} (by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact ⟨hzX,hzY⟩
      · exact ⟨hwX,hwY⟩)
  have hEq : z = w := by
    by_contra hn
    simp [hn] at hCount
  exact offer_eq_of_verts_eq (by rw [hzV,hwV,hEq])

/-- The actual two-closure third-seed case is the planted triangle and
its three extra spokes on four distinct labels. Exactly the indicated
one edge is the fresh extra; the other five are in the ordinary log. -/
theorem real_third_seed_two_offers_force_tetrahedron {m : ℕ} (L : BirthLog m) (T : Offer)
    (hP : ∀ i, pivotResource L i ∈ L.ordinary)
    (hI : L.initial = faceVerts T) (hS : L.seed = faceEdges T)
    (d : SeedTag L.seed) {x y : ℕ} {k : SeedTag L.seed}
    (hxy : x ≠ y)
    (hx : (actualOrdinaryCatalogueColourGeometry L T hP hI hS d).colour x = some k)
    (hy : (actualOrdinaryCatalogueColourGeometry L T hP hI hS d).colour y = none)
    (hn : y ∉ (actualOrdinaryCatalogueColourGeometry L T hP hI hS d).ends k)
    {U V : Offer} (hUV : U ≠ V) (hU : edge x y ∈ faceEdges U) (hV : edge x y ∈ faceEdges V)
    (hSUP : faceEdges U ⊆ insert (edge x y) L.ordinary)
    (hSVP : faceEdges V ⊆ insert (edge x y) L.ordinary) :
    ∃ z w, z ≠ w ∧ z ≠ x ∧ z ≠ y ∧ w ≠ x ∧ w ≠ y ∧
      faceVerts U = {x,y,z} ∧ faceVerts V = {x,y,w} ∧
      faceVerts T = {y,z,w} ∧
      edge x z ∈ L.ordinary ∧ edge x w ∈ L.ordinary ∧
      edge y z ∈ L.ordinary ∧ edge y w ∈ L.ordinary ∧ edge z w ∈ L.ordinary := by
  let G := actualOrdinaryCatalogueColourGeometry L T hP hI hS d
  obtain ⟨z,hzx,hzy,hzV,hzX,hzY⟩ := extra_offer_has_ordinary_common_tip L hxy hU hSUP
  obtain ⟨w,hwx,hwy,hwV,hwX,hwY⟩ := extra_offer_has_ordinary_common_tip L hxy hV hSVP
  have hzw : z ≠ w := fun he => hUV (offer_eq_of_verts_eq (by rw [hzV,hwV,he]))
  have hcZ : G.Adj y z := by change edge y z ∈ L.ordinary; exact hzY
  have hcW : G.Adj y w := by change edge y w ∈ L.ordinary; exact hwY
  obtain ⟨hZ,hW,_,_,_,_,_,hAdj⟩ :=
    G.third_seed_two_closures_force_missing_edge_K4 hx hy hn hzw hzX hwX hcZ hcW
  have hTip : faceVerts T = {y,z,w} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact hI ▸ (G.seed_none _).mpr hy
      · exact hI ▸ G.ends_subset _ hZ
      · exact hI ▸ G.ends_subset _ hW
    · rw [faceVerts_card]
      simp [hzy.symm,hwy.symm,hzw]
  exact ⟨z,w,hzw,hzx,hzy,hwx,hwy,hzV,hwV,hTip,hzX,hwX,hzY,hwY,hAdj⟩

end
end JSP960.TrueFourCycle
