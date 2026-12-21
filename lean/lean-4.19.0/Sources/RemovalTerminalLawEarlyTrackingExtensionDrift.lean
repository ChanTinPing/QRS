module

public import RemovalTerminalLawEarlyTrackingExtensionNoise
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq Offer

theorem extensionSum_incidence {I : Type*} (R : Finset I) (S : I→Finset Edge)
    (g : Graph) (f : Edge→ℝ) :
    (∑ x ∈ liveRootedExtensions R S g, ∑ e ∈ S x, f e) =
      ∑ e ∈ g.toFinset, (rootedIncidence R S g e:ℝ)*f e := by
  classical
  let W := liveRootedExtensions R S g
  have hs (x : I) (hx : x∈W) : S x ⊆ g.toFinset := by
    intro e he
    exact List.mem_toFinset.mpr ((Finset.mem_filter.mp hx).2 e he)
  calc
    _ = ∑ x ∈ W, ∑ e ∈ g.toFinset.filter (fun e => e∈S x), f e := by
      apply Finset.sum_congr rfl
      intro x hx
      congr 1
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun he => ⟨hs x hx he,he⟩,And.right⟩
    _ = ∑ e ∈ g.toFinset, ∑ x ∈ W.filter (fun x => e∈S x), f e := by
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_const,nsmul_eq_mul]
      rfl

/-- For each currently embedded template, count pairs and triples of its
edges in the next triangle. Unrestricted multiplicities can be kept
signed rather than majorized by the largest row. -/
noncomputable def extensionOverlapRank {I : Type*} (R : Finset I) (S : I → Finset Edge)
    (T : Finset Offer) (g : Graph) (k : ℕ) : ℝ :=
  ∑ x ∈ liveRootedExtensions R S g,
    ∑ t ∈ liveProposals T g, ((targetMultiplicity (S x) t).choose k:ℝ)

/-- Exact conditional drift numerator for a general live rooted family.
This is the quantity after all per-edge incidence weights are attached;
the finite same-step overlap correction is visible. -/
theorem rootedExtension_drift_numerator {I : Type*} (R : Finset I) (S : I → Finset Edge)
    (T : Finset Offer) (g : Graph) (hnd : g.Nodup) :
    (∑ u ∈ liveProposals T g,
      (((liveRootedExtensions R S g).card:ℝ)-((liveRootedExtensions R S (removeOffer g u)).card:ℝ))) =
      (∑ e ∈ g.toFinset, (rootedIncidence R S g e:ℝ)*((trackingWedges T g e).card:ℝ)) -
        extensionOverlapRank R S T g 2 + extensionOverlapRank R S T g 3 := by
  rw [rootedExtension_loss_sum R S T g hnd]
  simp_rw [seedHit_card_exact_rank_correction]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,extensionSum_incidence]
  rfl

theorem extension_overlap_budget {I : Type*} (R : Finset I) (S : I → Finset Edge)
    (T : Finset Offer) (g : Graph) (k : ℕ)
    (hcard : ∀ x ∈ liveRootedExtensions R S g, (S x).card=k) :
    0 ≤ extensionOverlapRank R S T g 2-extensionOverlapRank R S T g 3 ∧
    extensionOverlapRank R S T g 2-extensionOverlapRank R S T g 3 ≤
       ((liveRootedExtensions R S g).card:ℝ)*(k.choose 2:ℝ) := by
  let W := liveRootedExtensions R S g
  let A := liveProposals T g
  unfold extensionOverlapRank
  have hmono : (∑ x ∈ W, ∑ t ∈ A, ((targetMultiplicity (S x) t).choose 3:ℝ)) ≤
      ∑ x ∈ W, ∑ t ∈ A, ((targetMultiplicity (S x) t).choose 2:ℝ) := by
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro t _
    have hm : targetMultiplicity (S x) t≤3 := by
      unfold targetMultiplicity
      rw [←card_offerEdges t]
      exact Finset.card_le_card Finset.inter_subset_left
    have hi : targetMultiplicity (S x) t=0 ∨ targetMultiplicity (S x) t=1 ∨
        targetMultiplicity (S x) t=2 ∨ targetMultiplicity (S x) t=3 := by omega
    rcases hi with h|h|h|h <;> norm_num [h,Nat.choose_two_right,
        show Nat.choose 1 3=0 by decide]
  constructor
  · exact sub_nonneg.mpr hmono
  have hz : 0 ≤ (∑ x ∈ W, ∑ t ∈ A, ((targetMultiplicity (S x) t).choose 3:ℝ)) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  refine (sub_le_self _ hz).trans ?_
  calc
    _ ≤ ∑ _x ∈ W, (k.choose 2:ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      have h := seed_pair_overlaps_le (S x) A
      simp only [hcard x hx] at h
      exact_mod_cast h
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

/-- Projection onto the exact global triangle/resource center. Zero
unnormalized total deviation of the codegrees does not cancel the
incidence-weighted correction; the latter is explicitly preserved. -/
theorem rootedExtension_drift_signed {I : Type*} (R : Finset I) (S : I → Finset Edge)
    (T : Finset Offer) (g : Graph) (hnd : g.Nodup)
    (k : ℕ) (hcard : ∀ x ∈ liveRootedExtensions R S g, (S x).card=k) :
    let Q := ((liveProposals T g).card:ℝ);
    let m := (g.toFinset.card:ℝ);
    let W := ((liveRootedExtensions R S g).card:ℝ);
    (∑ u ∈ liveProposals T g,
      (((liveRootedExtensions R S g).card:ℝ)-((liveRootedExtensions R S (removeOffer g u)).card:ℝ))) =
      (3*Q/m)*k*W + (∑ e ∈ g.toFinset, ((rootedIncidence R S g e:ℝ)*
        (((trackingWedges T g e).card:ℝ)-3*Q/m))) -
        extensionOverlapRank R S T g 2 + extensionOverlapRank R S T g 3 := by
  let Q := ((liveProposals T g).card:ℝ)
  let m := (g.toFinset.card:ℝ)
  let W := ((liveRootedExtensions R S g).card:ℝ)
  have hc : (∑ e ∈ g.toFinset, (rootedIncidence R S g e:ℝ))=(k:ℝ)*W := by
    have he := (extensionSum_incidence R S g (fun _ => 1)).symm
    simp only [mul_one,Finset.sum_const,nsmul_eq_mul] at he
    rw [he]
    have hh : (∑ x ∈ liveRootedExtensions R S g, ((S x).card:ℝ)) =
        ∑ _x ∈ liveRootedExtensions R S g, (k:ℝ) := by
      exact Finset.sum_congr rfl (fun x hx => by rw [hcard x hx])
    rw [hh,Finset.sum_const,nsmul_eq_mul]
    change W*(k:ℝ)=(k:ℝ)*W
    ring
  dsimp only
  rw [rootedExtension_drift_numerator R S T g hnd]
  let c := 3*Q/m
  have hsum : (∑ e ∈ g.toFinset, ((rootedIncidence R S g e:ℝ)*
        (((trackingWedges T g e).card:ℝ)-c))) =
      (∑ e ∈ g.toFinset, ((rootedIncidence R S g e:ℝ)*((trackingWedges T g e).card:ℝ))) -
      (k:ℝ)*W*c := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hc]
  rw [show 3*((liveProposals T g).card:ℝ)/(g.toFinset.card:ℝ)=c by rfl,hsum]
  change _ = c*k*W+_-(extensionOverlapRank R S T g 2)+extensionOverlapRank R S T g 3
  ring

end JSP960.RemovalTerminalLaw
