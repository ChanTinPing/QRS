module

public import RemovalTerminalLawEarlyTrackingCenteredArm
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq Offer

/-- Exact anchored grouping under an arbitrary restriction map:
the signed contribution from the retained roles is paid by the
centered extension-fiber sizes, not the full larger count. -/
theorem rooted_fiber_weight_identity {I J : Type*} [DecidableEq J] (W : Finset I) (B : Finset J)
    (r : I→J) (h : ∀ u∈W, r u∈B) (weight : J→ℝ) (q : ℝ) :
    (∑ u ∈ W, weight (r u))-q*(∑ t ∈ B, weight t) =
      ∑ t ∈ B, ((((W.filter fun u => r u=t).card:ℝ)-q)*weight t) := by
  classical
  have H := (Finset.sum_fiberwise_of_maps_to (g:=r) h (fun u => weight (r u))).symm
  rw [H,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have he : (∑ u ∈ W.filter (fun u => r u=t), weight (r u)) =
      ∑ _u ∈ W.filter (fun u => r u=t), weight t := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [(Finset.mem_filter.mp hu).2]
  rw [he,Finset.sum_const,nsmul_eq_mul]
  ring

theorem rooted_fiber_weight_abs_le {I J : Type*} [DecidableEq J] (W : Finset I) (B : Finset J)
    (r : I→J) (h : ∀ u∈W, r u∈B) (weight : J→ℝ) (q D : ℝ)
    (hb : ∀ t∈B, |weight t|≤D) :
    |(∑ u ∈ W, weight (r u))-q*(∑ t ∈ B, weight t)| ≤
      D*(∑ t ∈ B, |((W.filter fun u => r u=t).card:ℝ)-q|) := by
  classical
  rw [rooted_fiber_weight_identity W B r h weight q,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro t ht
  rw [abs_mul,mul_comm D]
  exact mul_le_mul_of_nonneg_left (hb t ht) (abs_nonneg _)

theorem strictArmWitness_project (T : Finset Offer) (g : Graph) (e : Edge)
    (arm : Edge→Offer→Edge) :
    ∀ tu ∈ liveRootedExtensions (strictArmWitnessRoster T e arm) (armWitnessEdges e) g,
      tu.1 ∈ allPairWedges T g e := by
  rw [strictArmWitness_eq_offdiag,liveRootedExtensions_arm_eq]
  intro tu ht
  exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1

theorem strictArmWitness_fibre_card (T : Finset Offer) (g : Graph) (e : Edge)
    (arm : Edge→Offer→Edge) (t : Offer) (ht : t∈allPairWedges T g e) :
    let W := liveRootedExtensions (strictArmWitnessRoster T e arm) (armWitnessEdges e) g;
    (W.filter fun tu => tu.1=t).card =
      (((liveProposals T g).filter fun u => arm e t∈u.edges).erase t).card := by
  classical
  let W := liveRootedExtensions (strictArmWitnessRoster T e arm) (armWitnessEdges e) g
  change (W.filter fun tu => tu.1=t).card =
      (((liveProposals T g).filter fun u => arm e t∈u.edges).erase t).card
  have h (tu : Offer × Offer) :
      tu ∈ W.filter (fun tu => tu.1=t) ↔
        tu.1=t ∧ tu.2 ∈ ((liveProposals T g).filter (fun u => arm e t∈u.edges)).erase t := by
    have hW : W = (((allPairWedges T g e) ×ˢ (liveProposals T g)).filter
        (fun tu => arm e tu.1∈tu.2.edges)).filter (fun tu => tu.1≠tu.2) := by
      dsimp [W]
      rw [strictArmWitness_eq_offdiag,liveRootedExtensions_arm_eq]
    rw [hW]
    obtain ⟨v,u⟩ := tu
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_erase]
    constructor
    · rintro ⟨⟨⟨⟨_,hu⟩,ha⟩,hd⟩,rfl⟩
      exact ⟨rfl,Ne.symm hd,hu,ha⟩
    · rintro ⟨rfl,hneq,hu,ha⟩
      exact ⟨⟨⟨⟨ht,hu⟩,ha⟩,Ne.symm hneq⟩,rfl⟩
  apply Finset.card_bij (fun tu _ => tu.2)
  · intro tu htu
    exact ((h tu).mp htu).2
  · intro a ha b hb hab
    exact Prod.ext (((h a).mp ha).1.trans ((h b).mp hb).1.symm) hab
  · intro u hu
    exact ⟨(t,u),(h (t,u)).mpr ⟨rfl,hu⟩,rfl⟩

/-- For inherited arm roles the four-edge family's signed drift residual
is exactly weighted by its real per-wedge *off-diagonal* extension error. -/
theorem strictArm_inherited_weight (T : Finset Offer) (g : Graph) (e : Edge)
    (arm : Edge→Offer→Edge) (w : Offer→ℝ) (q : ℝ) :
    let B := allPairWedges T g e;
    let W := liveRootedExtensions (strictArmWitnessRoster T e arm) (armWitnessEdges e) g;
    (∑ tu ∈ W, w tu.1)-q*(∑ t ∈ B, w t) =
      ∑ t ∈ B, (((((liveProposals T g).filter fun u => arm e t∈u.edges).erase t).card:ℝ)-q)*w t := by
  classical
  let B := allPairWedges T g e
  let W := liveRootedExtensions (strictArmWitnessRoster T e arm) (armWitnessEdges e) g
  change (∑ tu ∈ W, w tu.1)-q*(∑ t ∈ B, w t) = _
  rw [rooted_fiber_weight_identity W B Prod.fst (strictArmWitness_project T g e arm)]
  apply Finset.sum_congr rfl
  intro t ht
  have H := strictArmWitness_fibre_card T g e arm t ht
  dsimp only at H
  rw [H]

end JSP960.RemovalTerminalLaw
