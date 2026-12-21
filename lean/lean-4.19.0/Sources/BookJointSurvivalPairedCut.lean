module

public import BookJointSurvivalAnalytic
public import BookJointSurvivalRows
public import BookJointSurvivalRepeatGeometry
@[expose] public section

/-!
A paired focus has disjoint candidate types once its common parent
triangle is omitted. The retained private pass cost then pays exactly
the removed failure factors, with no additional survival penalty.
-/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators

noncomputable local instance : DecidableEq Offer := Classical.decEq Offer

theorem offer_eq_of_two_edges {t u : Offer} {e f : Edge} (hne : e ≠ f)
    (ht₁ : e ∈ faceEdges t) (ht₂ : f ∈ faceEdges t)
    (hu₁ : e ∈ faceEdges u) (hu₂ : f ∈ faceEdges u) : t = u := by
  have he := face_edge_endpoints hu₁
  have hf := face_edge_endpoints hu₂
  apply offer_eq_of_verts_eq
  apply Finset.eq_of_subset_of_card_le
    (two_focus_resources_enroll_face ht₁ ht₂ hne he.1 he.2 hf.1 hf.2)
  rw [faceVerts_card,faceVerts_card]

theorem paired_lists_disjoint (offers : Finset Offer) {parent : Offer} {e f : Edge}
    (hne : e ≠ f) (he : e ∈ faceEdges parent) (hf : f ∈ faceEdges parent) :
    Disjoint (incidence offers e |>.erase parent) (incidence offers f |>.erase parent) := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu₁ hu₂
  have ht₁ := (Finset.mem_filter.mp (Finset.mem_erase.mp hu₁).2).2
  have ht₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp hu₂).2).2
  exact (Finset.mem_erase.mp hu₁).1 (offer_eq_of_two_edges hne ht₁ ht₂ he hf)

noncomputable def privateNoHit {I : Type*} (s : Finset I) (hit : I → ℝ) : ℝ :=
  ∏ i ∈ s, (1-hit i)

theorem privateNoHit_nonneg {I : Type*} (s : Finset I) (hit : I → ℝ)
    (hB : ∀ i ∈ s, hit i ≤ 1) : 0 ≤ privateNoHit s hit :=
  Finset.prod_nonneg fun j hj => sub_nonneg.mpr (hB j hj)

/-- Omitting a deterministic set of candidates changes the full pass
by the reciprocal of those missing failure factors. -/
theorem private_pruned_pass_bound {I : Type*} [DecidableEq I]
    (offers dropped : Finset I) (hit : I → ℝ) {U ε : ℝ}
    (hO : dropped ⊆ offers) (hε : ε < 1)
    (hHit : ∀ i ∈ offers, 0 ≤ hit i ∧ hit i ≤ 1)
    (hOmit : (∑ i ∈ dropped, hit i) ≤ ε)
    (hFull : privateNoHit offers hit ≤ U) :
    privateNoHit (offers \ dropped) hit ≤ U/(1-ε) := by
  have hDis := Finset.sdiff_disjoint (s := dropped) (t := offers)
  have hEq : privateNoHit offers hit =
      privateNoHit (offers \ dropped) hit * privateNoHit dropped hit := by
    unfold privateNoHit
    rw [← Finset.prod_union hDis,Finset.sdiff_union_of_subset hO]
  have hDen : 1-ε ≤ privateNoHit dropped hit :=
    (sub_le_sub_left hOmit 1).trans (private_omission_loss _ _ (fun i hi => hHit i (hO hi)))
  have hNonneg : 0 ≤ privateNoHit (offers \ dropped) hit :=
    privateNoHit_nonneg _ _ (fun i hi => (hHit i (Finset.mem_sdiff.mp hi).1).2)
  apply (le_div_iff₀ (sub_pos.mpr hε)).2
  calc
    _ ≤ privateNoHit (offers \ dropped) hit * privateNoHit dropped hit :=
      mul_le_mul_of_nonneg_left hDen hNonneg
    _ = privateNoHit offers hit := hEq.symm
    _ ≤ _ := hFull

/-- Two independent private lists, both at the selected raw time, give
Q(time)^2 times the square of the local relative perturbation. -/
theorem private_paired_pruned_pass_bound {I : Type*} [DecidableEq I]
    (s t Δs Δt : Finset I) (hit : I → ℝ) {Q δ ε : ℝ}
    (hQ : 0 ≤ Q) (hδ : 0 ≤ δ) (hε : ε < 1)
    (hSubS : Δs ⊆ s) (hSubT : Δt ⊆ t)
    (hHitS : ∀ i ∈ s, 0 ≤ hit i ∧ hit i ≤ 1)
    (hHitT : ∀ i ∈ t, 0 ≤ hit i ∧ hit i ≤ 1)
    (hOmitS : (∑ i ∈ Δs, hit i) ≤ ε) (hOmitT : (∑ i ∈ Δt, hit i) ≤ ε)
    (hFullS : privateNoHit s hit ≤ Q*(1+δ)) (hFullT : privateNoHit t hit ≤ Q*(1+δ)) :
    privateNoHit (s\Δs) hit * privateNoHit (t\Δt) hit ≤
      Q^2 * ((1+δ)/(1-ε))^2 := by
  have hS := private_pruned_pass_bound s Δs hit hSubS hε hHitS hOmitS hFullS
  have hT := private_pruned_pass_bound t Δt hit hSubT hε hHitT hOmitT hFullT
  have ht0 := privateNoHit_nonneg (t\Δt) hit (fun i hi => (hHitT i (Finset.mem_sdiff.mp hi).1).2)
  have hU : 0 ≤ Q*(1+δ)/(1-ε) := div_nonneg (by positivity) (sub_pos.mpr hε).le
  calc
    _ ≤ (Q*(1+δ)/(1-ε))*(Q*(1+δ)/(1-ε)) := mul_le_mul hS hT ht0 hU
    _ = _ := by ring

end JSP960.BookJointSurvival

