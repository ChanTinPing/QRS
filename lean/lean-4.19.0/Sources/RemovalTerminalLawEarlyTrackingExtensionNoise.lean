module

public import RemovalTerminalLawEarlyTrackingExtensions
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq Offer

/-- Number of current rooted occurrences using a given actual edge. -/
noncomputable def rootedIncidence {I : Type*} (R : Finset I) (S : I → Finset Edge)
    (g : Graph) (e : Edge) : ℕ :=
  ((liveRootedExtensions R S g).filter fun x => e∈S x).card

/-- A real triangle deletion destroys only occurrences containing one of
its three edges, so its squared jump is controlled by actual squared
incidence counts, not the square of the total number of occurrences. -/
theorem rootedExtension_jump_bound {I : Type*} (R : Finset I) (S : I → Finset Edge)
    (g : Graph) (hnd : g.Nodup) (u : Offer) :
    let X := ((liveRootedExtensions R S g).card:ℝ)-((liveRootedExtensions R S (removeOffer g u)).card:ℝ);
    0 ≤ X ∧ X^2 ≤ 3*(∑ e ∈ offerEdges u, ((rootedIncidence R S g e:ℝ)^2)) := by
  classical
  let W := liveRootedExtensions R S g
  let f (e : Edge) := ((rootedIncidence R S g e:ℝ))
  let X := (W.card:ℝ)-((liveRootedExtensions R S (removeOffer g u)).card:ℝ)
  have hsub : liveRootedExtensions R S (removeOffer g u) ⊆ W := by
    rw [liveRootedExtensions_after R S g hnd u]
    exact Finset.filter_subset _ _
  have h0 : 0≤X := sub_nonneg.mpr (by exact_mod_cast Finset.card_le_card hsub)
  refine ⟨h0,?_⟩
  have he : X = ((W.filter fun x => ¬∀ e ∈ S x, e∉u.edges).card:ℝ) := by
    rw [show X=(W.card:ℝ)-((liveRootedExtensions R S (removeOffer g u)).card:ℝ) by rfl,
      liveRootedExtensions_after R S g hnd u]
    have H := Finset.card_filter_add_card_filter_not (s:=W)
      (fun x => ∀ e ∈ S x, e∉u.edges)
    have H' : ((W.filter (fun x => ∀ e ∈ S x, e∉u.edges)).card:ℝ)+
        ((W.filter (fun x => ¬∀ e ∈ S x, e∉u.edges)).card:ℝ)=W.card := by exact_mod_cast H
    linarith only [H']
  have hset : W.filter (fun x => ¬∀ e ∈ S x, e∉u.edges) ⊆
      (offerEdges u).biUnion (fun e => W.filter (fun x => e∈S x)) := by
    intro x hx
    obtain ⟨hx,hbad⟩ := Finset.mem_filter.mp hx
    push Not at hbad
    obtain ⟨e,he,htu⟩ := hbad
    exact Finset.mem_biUnion.mpr ⟨e,(mem_offerEdges u e).mpr htu,Finset.mem_filter.mpr ⟨hx,he⟩⟩
  have hsum : X ≤ ∑ e ∈ offerEdges u, f e := by
    rw [he]
    simp only [f,rootedIncidence]
    exact_mod_cast (Finset.card_le_card hset).trans (Finset.card_biUnion_le)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (offerEdges u) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,card_offerEdges,Nat.cast_ofNat] at hCS
  exact (pow_le_pow_left₀ h0 hsum 2).trans hCS

theorem trueTriangle_sum_edgeWeight (T : Finset Offer) (g : Graph) (f : Edge → ℝ) :
    (∑ u ∈ liveProposals T g, ∑ e ∈ offerEdges u, f e) =
      ∑ e ∈ g.toFinset, ((trackingWedges T g e).card:ℝ)*f e := by
  classical
  let A := liveProposals T g
  have hs (u : Offer) (hu : u∈A) : offerEdges u ⊆ g.toFinset := by
    intro e he
    exact List.mem_toFinset.mpr ((eligible_iff_edges.mp (Finset.mem_filter.mp hu).2) e
      ((mem_offerEdges u e).mp he))
  calc
    _ = ∑ u ∈ A, ∑ e ∈ g.toFinset.filter (fun e => e∈offerEdges u), f e := by
      apply Finset.sum_congr rfl
      intro u hu
      congr 1
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun he => ⟨hs u hu he,he⟩,And.right⟩
    _ = ∑ e ∈ g.toFinset, ∑ u ∈ A.filter (fun u => e∈offerEdges u), f e := by
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      have h : A.filter (fun u => e∈offerEdges u)=trackingWedges T g e := by
        ext t
        simp [A,liveProposals,trackingWedges,mem_offerEdges,and_assoc]
      rw [h,Finset.sum_const,nsmul_eq_mul]

/-- Second moment for one real step, charged to tested-edge extension
counts weighted by the true codegree of the resource. -/
theorem rootedExtension_secondMoment {I : Type*} (R : Finset I) (S : I → Finset Edge)
    (T : Finset Offer) (g : Graph) (hnd : g.Nodup) :
    let A := liveProposals T g;
    (∑ u ∈ A, (((liveRootedExtensions R S g).card:ℝ)-
        ((liveRootedExtensions R S (removeOffer g u)).card:ℝ))^2)/(A.card:ℝ) ≤
      3*(∑ e ∈ g.toFinset, ((trackingWedges T g e).card:ℝ)*(rootedIncidence R S g e:ℝ)^2)/(A.card:ℝ) := by
  dsimp only
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [←trueTriangle_sum_edgeWeight T g (fun e => (rootedIncidence R S g e:ℝ)^2),Finset.mul_sum]
  exact Finset.sum_le_sum fun u _ => (rootedExtension_jump_bound R S g hnd u).2

end JSP960.RemovalTerminalLaw
