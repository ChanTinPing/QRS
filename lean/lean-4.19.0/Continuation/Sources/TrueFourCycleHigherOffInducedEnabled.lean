module

public import BookJointSurvivalBirthLog
public import TrueFourCycleNaturalMeanDecomposition
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped Classical
noncomputable section

theorem higher_induced_seed_enabled_iff {H : Finset Edge} {U : Offer}
    (seen : Finset ℕ) (hHost : faceEdges U ⊆ H) :
    enabled (within seen H) U = true ↔ ¬faceVerts U ⊆ seen := by
  classical
  constructor
  · intro hEn hAll
    have hSub : faceEdges U ⊆ within seen H := by
      intro e he
      have hE := face_edge_endpoints he
      exact Finset.mem_filter.mpr ⟨hHost he,hAll hE.1,hAll hE.2⟩
    simp [enabled,Finset.inter_eq_left.mpr hSub,faceEdges_card] at hEn
  · intro hOff
    unfold enabled
    apply decide_eq_true
    by_contra! hMany
    have hTwo : 1 < (faceEdges U ∩ within seen H).card := by omega
    obtain ⟨e,he,f,hf,hn⟩ := Finset.one_lt_card.mp hTwo
    obtain ⟨heT,heS⟩ := Finset.mem_inter.mp he
    obtain ⟨hfT,hfS⟩ := Finset.mem_inter.mp hf
    have he' := (Finset.mem_filter.mp heS).2
    have hf' := (Finset.mem_filter.mp hfS).2
    exact hOff (two_focus_resources_enroll_face heT hfT hn he'.1 he'.2 hf'.1 hf'.2)

/-- Explicit geometry of the paper's pre-v stage; no assumption that the
full log has ordinary pivots is permitted. -/
theorem higher_sole_extra_parent_not_extra_before_endpoint {m : ℕ} (L : BirthLog m)
    (u v : ℕ) (_hv : L.rank u ≤ L.rank v) (i : Fin m)
    (hi : L.rank (L.label i) ≤ L.rank v) :
    edge (L.parent i false) (L.parent i true) ≠ edge u v := by
  intro h
  rcases edge_eq_iff.mp h with ⟨_,hv'⟩ | ⟨hv',_⟩
  · have hp := L.older i true
    rw [hv'] at hp
    omega
  · have hp := L.older i false
    rw [hv'] at hp
    omega

#print axioms higher_induced_seed_enabled_iff
#print axioms higher_sole_extra_parent_not_extra_before_endpoint
end
end JSP960.TrueFourCycle
