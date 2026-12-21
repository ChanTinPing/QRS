module

public import TrueFourCycleHigherOffExceptionalCornerPair
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped Classical
noncomputable section

/-- In the singleton-excess regime, every palette entry comes from
the same edge uv and one of v's two actual earlier parents. -/
theorem higher_off_palette_colour_decoded {m : ℕ} (L : BirthLog m)
    (u : ℕ) (i : Fin m) (hUV : L.rank u≤L.rank (L.label i))
    (hE : L.extra={edge u (L.label i)}) {p : Edge}
    (hp : p∈higherOffExceptionalPalette L (edge u (L.label i))) :
    ∃ z∈L.backSlots (L.label i),
      L.rank z<L.rank (L.label i) ∧
      edge u z∈L.ordinary ∧ edge (L.label i) z∈L.ordinary ∧
      (p=higherOffBirthAnchor L (edge u (L.label i)) ∨
       p=higherOffBirthAnchor L (edge u z) ∨
       p=higherOffBirthAnchor L (pivotResource L i)) := by
  obtain ⟨U,hAd,hNot,hUVF,f,hf,hfp⟩ := hp
  obtain ⟨hu,hv,huv⟩ := edge_mem_faceEdges_iff.mp hUVF
  obtain ⟨z,hz,hzu,hzv,hVerts⟩ := third_vertex hu hv huv
  have hEF := faceEdges_eq_of_three hu hv hz huv hzu.symm hzv.symm
  have hUZ : edge u z∈faceEdges U := edge_mem_faceEdges_iff.mpr ⟨hu,hz,hzu.symm⟩
  have hVZ : edge (L.label i) z∈faceEdges U := edge_mem_faceEdges_iff.mpr ⟨hv,hz,hzv.symm⟩
  have hUZne : edge u z≠edge u (L.label i) := by simp [edge_eq_iff,hzv,hzu]
  have hVZne : edge (L.label i) z≠edge u (L.label i) := by simp [edge_eq_iff,huv,Ne.symm huv,hzu]
  have hOrd (e : Edge) (he : e∈faceEdges U) (hne : e≠edge u (L.label i)) :
      e∈L.ordinary := by
    have hn : e∉L.extra := by simpa only [hE,Finset.mem_singleton] using hne
    exact (Finset.mem_union.mp (hAd.1 he)).resolve_right
      (show e∉L.asEnrollment.extra from hn)
  have huO := hOrd _ hUZ hUZne
  have hvO := hOrd _ hVZ hVZne
  obtain ⟨hzP,hvHome⟩ := higher_off_one_extra_exceptional_v_home L i u z U hUV hE
    hu hv hz huv hzu.symm hzv.symm hAd.2 hNot huO hvO
  have hzR : L.rank z<L.rank (L.label i) := by
    have h := hzP
    rw [L.backSlots_at_birth i] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact L.older i false
    · exact L.older i true
  refine ⟨z,hzP,hzR,huO,hvO,?_⟩
  rw [hEF] at hf
  simp only [Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl|rfl|rfl
  · exact Or.inl hfp.symm
  · exact Or.inr (Or.inl hfp.symm)
  · exact Or.inr (Or.inr (hfp.symm.trans hvHome))

#print axioms higher_off_palette_colour_decoded
end
end JSP960.TrueFourCycle
