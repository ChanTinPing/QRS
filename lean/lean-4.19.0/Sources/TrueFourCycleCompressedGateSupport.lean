module

public import TrueFourCycleExtraArmNoReturn
@[expose] public section

/-! Compress actual cross-basin motion on the one-extra sector to the
bounded set of genuine exceptional labels. The bound is independent
of the lengths of the positive witnesses. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem admitted_foreign_basin_face_is_oneExtraFace {m : ℕ} (L : BirthLog m)
    (os : Finset Offer) {T : Offer} (hT : T ∈ os) (hA : L.asEnrollment.admitted T)
    (x : Edge) (hOne : L.extra ⊆ {x})
    {e f a b : Edge} (he : e ∈ faceEdges T) (hf : f ∈ faceEdges T)
    (hea : registryAncestor L e a) (hfb : registryAncestor L f b) (hab : a ≠ b) :
    T ∈ oneExtraFaces L.asEnrollment os x := by
  classical
  have hn : ¬ L.asEnrollment.birthFace T := by
    intro h
    obtain ⟨q,hQ⟩ := registryAncestor_ordinary_birth_face L h
    exact hab ((registryAncestor_unique L hea (hQ e he)).trans
      (registryAncestor_unique L hfb (hQ f hf)).symm)
  obtain ⟨hx,_⟩ := one_extra_basin_crossing_contains_actual_extra L hA x hOne he hf hea hfb hab
  apply Finset.mem_filter.mpr
  refine ⟨hT,hx,?_,hA.2,hn⟩
  intro u hu
  have hu' := Finset.mem_sdiff.mp hu
  apply (Finset.mem_union.mp (hA.1 hu'.1)).resolve_right
  exact fun hh => hu'.2 (hOne hh)

theorem one_extra_actual_basin_gate_support {m : ℕ} (L : BirthLog m)
    (os : Finset Offer) {u v : ℕ} (huv : u ≠ v) (hOne : L.extra ⊆ {edge u v}) :
    ∃ gates : Finset Offer, gates.card ≤ 2 ∧
      (∀ T ∈ os, L.asEnrollment.admitted T →
        ∀ e ∈ faceEdges T, ∀ f ∈ faceEdges T,
        ∀ a b, registryAncestor L e a → registryAncestor L f b → a ≠ b → T ∈ gates) ∧
      ∀ T ∈ gates, ∀ f ∈ faceEdges T,
        registryAncestor L f (edge u v) → f = edge u v := by
  classical
  let gates := oneExtraFaces L.asEnrollment os (edge u v)
  refine ⟨gates,one_extra_faces_card L.asEnrollment os u v,?_,?_⟩
  · intro T ht hA e he f hf a b ha hb hab
    exact admitted_foreign_basin_face_is_oneExtraFace L os ht hA (edge u v) hOne he hf ha hb hab
  · intro T ht f hf hA
    have hT := (Finset.mem_filter.mp ht).2
    have hSup : faceEdges T ⊆ insert (edge u v) L.ordinary := by
      intro x hx
      by_cases h : x = edge u v
      · simp [h]
      · exact Finset.mem_insert_of_mem (hT.2.1 (Finset.mem_sdiff.mpr ⟨hx,by simpa using h⟩))
    exact no_descendant_off_extra_in_exceptional_face L huv hT.1 hSup hT.2.2.1 hT.2.2.2 hf hA

end
end JSP960.TrueFourCycle

