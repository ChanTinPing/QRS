module

public import RemovalTerminalLawEarlyTrackingExtensionDrift
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

/-- The actual error above the leading removal of k resource edges.
Both overlaps and the signed incidence-weighted codegrees remain. -/
noncomputable def rootedExtensionDriftError {I : Type*} (R : Finset I) (S : I→Finset Edge)
    (T : Finset Offer) (g : Graph) : ℝ :=
  let Q := ((liveProposals T g).card:ℝ)
  let m := (g.toFinset.card:ℝ)
  ((∑ e ∈ g.toFinset, ((rootedIncidence R S g e:ℝ)*
    (((trackingWedges T g e).card:ℝ)-3*Q/m))) -
      extensionOverlapRank R S T g 2 + extensionOverlapRank R S T g 3)/Q

theorem rootedExtension_loss_expectation {I : Type*} (R : Finset I) (S : I→Finset Edge)
    (T : Finset Offer) (g : Graph) (hnd : g.Nodup) (hne : (liveProposals T g).Nonempty)
    (k : ℕ) (hcard : ∀ x ∈ liveRootedExtensions R S g, (S x).card=k) :
    let Q := ((liveProposals T g).card:ℝ);
    let m := (g.toFinset.card:ℝ);
    let W := ((liveRootedExtensions R S g).card:ℝ);
    (∑ u ∈ liveProposals T g,
      (((liveRootedExtensions R S g).card:ℝ)-((liveRootedExtensions R S (removeOffer g u)).card:ℝ)))/Q =
      (3*k/m)*W + rootedExtensionDriftError R S T g := by
  dsimp only
  have hQ : 0 < ((liveProposals T g).card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  have H := rootedExtension_drift_signed R S T g hnd k hcard
  dsimp only at H
  rw [H,rootedExtensionDriftError]
  field_simp [hQ.ne']
  ring

set_option maxHeartbeats 800000 in
/-- Same-clock drift of a full rooted extension centered at its actual
base count. A two-edge extension ratio has exact negative leading
drift 3k/m and explicit O(m⁻²) curvature. No stochastic independence
between the full extension and the base has been inserted. -/
theorem rootedExtension_centered_twoEdge_drift {I J : Type*}
    (R : Finset I) (S : I→Finset Edge) (R₀ : Finset J) (S₀ : J→Finset Edge)
    (T : Finset Offer) (g : Graph) (hnd : g.Nodup) (hne : (liveProposals T g).Nonempty)
    (l : ℕ) (q : ℝ)
    (hfull : ∀ x ∈ liveRootedExtensions R S g, (S x).card=l+2)
    (hbase : ∀ x ∈ liveRootedExtensions R₀ S₀ g, (S₀ x).card=l) :
    let A := liveProposals T g;
    let Q := (A.card:ℝ);
    let m := (g.toFinset.card:ℝ);
    let qp := q*(1-3/m)^2;
    let W (G : Graph) := ((liveRootedExtensions R S G).card:ℝ);
    let B (G : Graph) := ((liveRootedExtensions R₀ S₀ G).card:ℝ);
    (∑ u ∈ A, ((W (removeOffer g u)-qp*B (removeOffer g u))-(W g-q*B g)))/Q =
      -(3*((l:ℝ)+2)/m)*(W g-q*B g) - rootedExtensionDriftError R S T g +
      qp*rootedExtensionDriftError R₀ S₀ T g +
      q*(-(9+18*(l:ℝ))/m^2+27*(l:ℝ)/m^3)*B g := by
  let A := liveProposals T g
  let Q := (A.card:ℝ)
  let m := (g.toFinset.card:ℝ)
  let qp := q*(1-3/m)^2
  let W (G : Graph) := ((liveRootedExtensions R S G).card:ℝ)
  let B (G : Graph) := ((liveRootedExtensions R₀ S₀ G).card:ℝ)
  have hQ : 0 < Q := by
    change (0:ℝ)<((liveProposals T g).card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hne
  have hne' := hne
  obtain ⟨u,hu⟩ := hne'
  have hmem : (u.a,u.b)∈g := ((Finset.mem_filter.mp hu).2).1
  have hm : 0 < m := by
    change (0:ℝ)<(g.toFinset.card:ℝ)
    exact_mod_cast Finset.card_pos.mpr ⟨_,List.mem_toFinset.mpr hmem⟩
  have hstep (u : Offer) :
      ((W (removeOffer g u)-qp*B (removeOffer g u))-(W g-q*B g)) =
        -(W g-W (removeOffer g u))+qp*(B g-B (removeOffer g u))+(q-qp)*B g := by ring
  have hfull' := rootedExtension_loss_expectation R S T g hnd hne (l+2) hfull
  have hbase' := rootedExtension_loss_expectation R₀ S₀ T g hnd hne l hbase
  dsimp only at hfull' hbase'
  push_cast at hfull'
  change (∑ u ∈ A, (W g-W (removeOffer g u)))/Q =
      (3*((l:ℝ)+2)/m)*W g+rootedExtensionDriftError R S T g at hfull'
  change (∑ u ∈ A, (B g-B (removeOffer g u)))/Q =
      (3*(l:ℝ)/m)*B g+rootedExtensionDriftError R₀ S₀ T g at hbase'
  change (∑ u ∈ A, ((W (removeOffer g u)-qp*B (removeOffer g u))-(W g-q*B g)))/Q =
    -(3*((l:ℝ)+2)/m)*(W g-q*B g) - rootedExtensionDriftError R S T g +
      qp*rootedExtensionDriftError R₀ S₀ T g + q*(-(9+18*(l:ℝ))/m^2+27*(l:ℝ)/m^3)*B g
  simp_rw [hstep]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,add_div,add_div,neg_div,mul_div_assoc,hfull',hbase']
  have he : (A.card:ℝ)*((q-qp)*B g)/Q=(q-qp)*B g := mul_div_cancel_left₀ _ hQ.ne'
  rw [he]
  dsimp [qp]
  field_simp [hm.ne']
  ring


set_option maxHeartbeats 700000 in
/-- Centering with any consecutive deterministic reference coefficients.
This includes BFL's single-edge prefix step as well as a triangular
two-edge attachment. The dynamics use one shared accepted triangle. -/
theorem rootedExtension_centered_any_ratio_drift {I J : Type*}
    (R : Finset I) (S : I→Finset Edge) (R₀ : Finset J) (S₀ : J→Finset Edge)
    (T : Finset Offer) (g : Graph) (hnd : g.Nodup) (hne : (liveProposals T g).Nonempty)
    (k l : ℕ) (q qp : ℝ)
    (hfull : ∀ x ∈ liveRootedExtensions R S g, (S x).card=k)
    (hbase : ∀ x ∈ liveRootedExtensions R₀ S₀ g, (S₀ x).card=l) :
    let A := liveProposals T g;
    let Q := (A.card:ℝ);
    let m := (g.toFinset.card:ℝ);
    let W (G : Graph) := ((liveRootedExtensions R S G).card:ℝ);
    let B (G : Graph) := ((liveRootedExtensions R₀ S₀ G).card:ℝ);
    (∑ u ∈ A, ((W (removeOffer g u)-qp*B (removeOffer g u))-(W g-q*B g)))/Q =
      -(3*(k:ℝ)/m)*(W g-q*B g) - rootedExtensionDriftError R S T g +
      qp*rootedExtensionDriftError R₀ S₀ T g +
      (q-qp+3*(l:ℝ)/m*qp-3*(k:ℝ)/m*q)*B g := by
  let A := liveProposals T g
  let Q := (A.card:ℝ)
  let m := (g.toFinset.card:ℝ)
  let W (G : Graph) := ((liveRootedExtensions R S G).card:ℝ)
  let B (G : Graph) := ((liveRootedExtensions R₀ S₀ G).card:ℝ)
  have hQ : 0<Q := by
    change (0:ℝ)<((liveProposals T g).card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hne
  have hstep (u : Offer) :
      ((W (removeOffer g u)-qp*B (removeOffer g u))-(W g-q*B g)) =
        -(W g-W (removeOffer g u))+qp*(B g-B (removeOffer g u))+(q-qp)*B g := by ring
  have hfull' := rootedExtension_loss_expectation R S T g hnd hne k hfull
  have hbase' := rootedExtension_loss_expectation R₀ S₀ T g hnd hne l hbase
  change (∑ u ∈ A, (W g-W (removeOffer g u)))/Q =
      (3*(k:ℝ)/m)*W g+rootedExtensionDriftError R S T g at hfull'
  change (∑ u ∈ A, (B g-B (removeOffer g u)))/Q =
      (3*(l:ℝ)/m)*B g+rootedExtensionDriftError R₀ S₀ T g at hbase'
  change (∑ u ∈ A, ((W (removeOffer g u)-qp*B (removeOffer g u))-(W g-q*B g)))/Q = _
  simp_rw [hstep]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,add_div,add_div,neg_div,mul_div_assoc,hfull',hbase']
  have he : (A.card:ℝ)*((q-qp)*B g)/Q=(q-qp)*B g := mul_div_cancel_left₀ _ hQ.ne'
  rw [he]
  ring

theorem oneEdge_prefix_curvature (q m l : ℝ) (hm : m≠0) :
    q-q*(1-3/m)+3*l/m*(q*(1-3/m))-3*(l+1)/m*q= -9*l*q/m^2 := by
  field_simp [hm]
  ring

end JSP960.RemovalTerminalLaw
