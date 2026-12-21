module

public import TrueFourCycleExtraDescendants
@[expose] public section

/-! The true one-extra geometry has no hidden later return from the
branch grafted on the extra edge: every exceptional face through it
uses only vertices at most as old as its later endpoint. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

private theorem parentSlot_older {m : ℕ} (L : BirthLog m) {x y : ℕ}
    (h : x ∈ L.backSlots y) : L.rank x < L.rank y := by
  by_cases hY : ∃ i, L.label i = y
  · obtain ⟨i,rfl⟩ := hY
    rw [L.backSlots_at_birth] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact L.older i false
    · exact L.older i true
  · simp [BirthLog.backSlots,hY] at h

private theorem resource_ancestor_rank_le {m : ℕ} (L : BirthLog m) {f a : Edge}
    (h : Relation.ReflTransGen (L.asResourceForest.upOutside ∅) f a) :
    L.resourceRank a ≤ L.resourceRank f := by
  induction h with
  | refl => rfl
  | @tail u v _ ht ih =>
    exact ((L.asResourceForest.depth_strict u ht.1 v ht.2.2.2.2).le).trans ih

theorem registryAncestor_rank_strict {m : ℕ} (L : BirthLog m) {f a : Edge}
    (ha : registryAncestor L f a) (hf : f ≠ a) :
    L.resourceRank a < L.resourceRank f := by
  rcases ha.2.2.2.cases_head with h | ⟨b,hHead,hTail⟩
  · exact False.elim (hf h)
  · exact (resource_ancestor_rank_le L hTail).trans_lt
      (L.asResourceForest.depth_strict f hHead.1 b hHead.2.2.2.2)

theorem true_exceptional_one_extra_face_rank {m : ℕ} (L : BirthLog m) {T : Offer} {x y : ℕ}
    (hxy : x ≠ y) (he : edge x y ∈ faceEdges T)
    (hSup : faceEdges T ⊆ insert (edge x y) L.ordinary)
    (hEnabled : enabled L.seed T = true)
    (hNonbirth : ¬ L.asEnrollment.birthFace T) :
    ∀ f ∈ faceEdges T, L.resourceRank f ≤ L.resourceRank (edge x y) := by
  wlog hRank : L.rank x ≤ L.rank y generalizing x y
  · have he' : edge y x ∈ faceEdges T := by simpa only [edge_comm y x] using he
    have hS' : faceEdges T ⊆ insert (edge y x) L.ordinary := by simpa only [edge_comm y x] using hSup
    simpa only [edge_comm y x] using this hxy.symm he' hS' (show L.rank y ≤ L.rank x by omega)
  obtain ⟨z,hzx,hzy,hF,hOX,hOY⟩ := extra_offer_has_ordinary_common_tip L hxy he hSup
  have hV := edge_mem_faceEdges_iff.mp he
  have hz : z ∈ faceVerts T := by rw [hF]; simp
  have hPar : z ∈ L.asEnrollment.parents y :=
    one_extra_backwards hV.1 hV.2.1 hz hxy hzx.symm hzy.symm hRank hEnabled hNonbirth hOX hOY
  have hLt : L.rank z < L.rank y := parentSlot_older L hPar
  have hU (v : ℕ) (hv : v ∈ faceVerts T) : L.rank v ≤ L.rank y := by
    rw [hF] at hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hRank
    · rfl
    · exact hLt.le
  intro f hf
  have hEnd := face_edge_endpoints hf
  unfold BirthLog.resourceRank
  rw [show max (L.rank (edge x y).1) (L.rank (edge x y).2) = L.rank y from by
    change L.resourceRank (edge x y) = L.rank y
    rw [L.resourceRank_edge,max_eq_right hRank]]
  exact max_le (hU _ hEnd.1) (hU _ hEnd.2)

/-- The only contact of a true exceptional face with the basin grown
from its one extra is the extra edge itself. -/
theorem no_descendant_off_extra_in_exceptional_face {m : ℕ} (L : BirthLog m)
    {T : Offer} {x y : ℕ} (hxy : x ≠ y) (he : edge x y ∈ faceEdges T)
    (hSup : faceEdges T ⊆ insert (edge x y) L.ordinary)
    (hEnabled : enabled L.seed T = true) (hNonbirth : ¬ L.asEnrollment.birthFace T)
    {f : Edge} (hf : f ∈ faceEdges T) (hA : registryAncestor L f (edge x y)) :
    f = edge x y := by
  by_contra hn
  exact (not_lt_of_ge (true_exceptional_one_extra_face_rank L hxy he hSup hEnabled hNonbirth f hf))
    (registryAncestor_rank_strict L hA hn)

end
end JSP960.TrueFourCycle

