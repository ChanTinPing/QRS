module

public import RemovalTerminalLawEarlyTrackingSpread
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq Offer

/-- Fix any finite roster of rooted injective template embeddings.
The edges `S x` are only those that the occurrence tests (e.g. no
conditions on the edge between the two roots). -/
noncomputable def liveRootedExtensions {I : Type*} (R : Finset I)
    (S : I → Finset Edge) (g : Graph) : Finset I :=
  R.filter (fun x => ∀ e ∈ S x, e ∈ g)

/-- Exact pathwise deletion of rooted extension images. -/
theorem liveRootedExtensions_after {I : Type*} (R : Finset I) (S : I → Finset Edge)
    (g : Graph) (hnd : g.Nodup) (u : Offer) :
    liveRootedExtensions R S (removeOffer g u) =
      (liveRootedExtensions R S g).filter (fun x => ∀ e ∈ S x, e ∉ u.edges) := by
  classical
  ext x
  simp only [liveRootedExtensions, Finset.mem_filter]
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨⟨hx,fun e he => mem_of_mem_remove (h e he)⟩,
      fun e he htouch => not_mem_remove_of_touched hnd htouch (h e he)⟩
  · rintro ⟨⟨hx,hg⟩,h⟩
    exact ⟨hx,fun e he => remove_preserves_untouched (hg e he) (h e he)⟩

set_option maxHeartbeats 550000 in
/-- First principle for self-correcting extension variables: conditional
mean loss is exactly the sum of the hazards of genuine live rooted
occurrences. This is not a product measure or a splitting independence. -/
theorem rootedExtension_loss_sum {I : Type*} (R : Finset I) (S : I → Finset Edge)
    (T : Finset Offer) (g : Graph) (hnd : g.Nodup) :
    (∑ u ∈ liveProposals T g,
      (((liveRootedExtensions R S g).card:ℝ)-((liveRootedExtensions R S (removeOffer g u)).card:ℝ))) =
      ∑ x ∈ liveRootedExtensions R S g, ((seedHitChoices T (S x) g).card:ℝ) := by
  classical
  let W := liveRootedExtensions R S g
  let A := liveProposals T g
  have hl (u : Offer) : (W.card:ℝ)-((liveRootedExtensions R S (removeOffer g u)).card:ℝ) =
      ∑ x ∈ W, if touches (S x).toList u=true then (1:ℝ) else 0 := by
    have he (x : I) : (∀ e ∈ S x, e ∉ u.edges) ↔ ¬touches (S x).toList u=true := by
      rw [touches_iff_multiplicity]
      constructor
      · intro hn hp
        obtain ⟨e,he⟩ := Finset.card_pos.mp hp
        exact hn e (Finset.mem_inter.mp he).2
          ((mem_offerEdges u e).mp (Finset.mem_inter.mp he).1)
      · intro hn e he heu
        exact hn (Finset.card_pos.mpr ⟨e,Finset.mem_inter.mpr ⟨(mem_offerEdges u e).mpr heu,he⟩⟩)
    rw [liveRootedExtensions_after R S g hnd u]
    simp_rw [he]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    have hs : ((W.filter (fun x => ¬touches (S x).toList u=true)).card:ℝ)+
        ((W.filter (fun x => touches (S x).toList u=true)).card:ℝ) = W.card := by
      have hN := Finset.card_filter_add_card_filter_not (s := W) (fun x => touches (S x).toList u=true)
      have hN' : ((W.filter (fun x => ¬touches (S x).toList u=true)).card +
          (W.filter (fun x => touches (S x).toList u=true)).card)=W.card := by omega
      exact_mod_cast hN'
    linarith only [hs]
  change (∑ u ∈ A, ((W.card:ℝ)-((liveRootedExtensions R S (removeOffer g u)).card:ℝ))) = _
  simp_rw [hl]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

/-- The two-edge and three-edge overlap ranks are explicitly retained
when summing true triangle hazards for general rooted extensions. -/
theorem seedHit_card_exact_rank_correction (T : Finset Offer) (F : Finset Edge) (g : Graph) :
    ((seedHitChoices T F g).card:ℝ) =
      (∑ e ∈ F, ((trackingWedges T g e).card:ℝ)) -
      (∑ t ∈ liveProposals T g, ((targetMultiplicity F t).choose 2:ℝ)) +
      (∑ t ∈ liveProposals T g, ((targetMultiplicity F t).choose 3:ℝ)) := by
  classical
  let A := liveProposals T g
  have hh (e : Edge) : ((trackingWedges T g e).card:ℝ) =
      ∑ _t ∈ A.filter (fun t => e∈offerEdges t), (1:ℝ) := by
    have hs : trackingWedges T g e = A.filter (fun t => e∈offerEdges t) := by
      ext t
      simp [trackingWedges,liveProposals,A,mem_offerEdges,and_assoc]
    rw [hs, Finset.sum_const,nsmul_eq_mul,mul_one]
  simp_rw [hh]
  rw [seed_weighted_wedge_sum]
  have hleft : ((seedHitChoices T F g).card:ℝ) =
      ∑ t ∈ A, if touches F.toList t=true then (1:ℝ) else 0 := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [hleft,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have hm : targetMultiplicity F t ≤ 3 := by
    unfold targetMultiplicity
    rw [←card_offerEdges t]
    exact Finset.card_le_card Finset.inter_subset_left
  have h : targetMultiplicity F t=0 ∨ targetMultiplicity F t=1 ∨
      targetMultiplicity F t=2 ∨ targetMultiplicity F t=3 := by omega
  rcases h with h0|h1|h2|h3
  · norm_num [touches_iff_multiplicity,h0]
  · norm_num [touches_iff_multiplicity,h1,show Nat.choose 1 3=0 by decide]
  · norm_num [touches_iff_multiplicity,h2,Nat.choose_two_right]
  · norm_num [touches_iff_multiplicity,h3,Nat.choose_two_right]

end JSP960.RemovalTerminalLaw
