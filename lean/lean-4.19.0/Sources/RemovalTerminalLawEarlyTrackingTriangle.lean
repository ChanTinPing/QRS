module

public import RemovalTerminalLawEarlyTrackingSpread
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq Offer

theorem distinct_offer_overlap_le_one (u t : Offer) (h : u ≠ t) :
    (targetMultiplicity (offerEdges u) t) ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro a b ha hb
  by_contra hab
  have ha' := Finset.mem_inter.mp ha
  have hb' := Finset.mem_inter.mp hb
  exact h (offer_eq_of_two_edges hab ((mem_offerEdges u a).mp ha'.2)
    ((mem_offerEdges u b).mp hb'.2) ((mem_offerEdges t a).mp ha'.1)
    ((mem_offerEdges t b).mp hb'.1))

theorem live_after_eq_nonhit (T : Finset Offer) (g : Graph) (hnd : g.Nodup) (u : Offer) :
    liveProposals T (removeOffer g u) =
      liveProposals T g \ seedHitChoices T (offerEdges u) g := by
  ext t
  simp only [liveProposals,seedHitChoices,Finset.mem_filter,Finset.mem_sdiff,
    eligible_after_remove_iff g hnd]
  rw [touches_iff_multiplicity]
  constructor
  · rintro ⟨ht,hel,hno⟩
    refine ⟨⟨ht,hel⟩,fun hh => ?_⟩
    obtain ⟨e,he⟩ := Finset.card_pos.mp hh.2
    have he' := Finset.mem_inter.mp he
    exact hno e ((mem_offerEdges t e).mp he'.1) ((mem_offerEdges u e).mp he'.2)
  · rintro ⟨⟨ht,hel⟩,hh⟩
    refine ⟨ht,hel,fun e he heu => hh ⟨⟨ht,hel⟩,?_⟩⟩
    exact Finset.card_pos.mpr ⟨e,Finset.mem_inter.mpr
      ⟨(mem_offerEdges t e).mpr he,(mem_offerEdges u e).mpr heu⟩⟩

/-- Sum of the three codegrees counts the deleted triangle three times
and every other actually affected live triangle exactly once. -/
theorem triangle_loss_one (T : Finset Offer) (g : Graph) (hnd : g.Nodup)
    (u : Offer) (hu : u∈liveProposals T g) :
    ((liveProposals T g).card:ℝ)-((liveProposals T (removeOffer g u)).card:ℝ) =
      (∑ e ∈ offerEdges u, (trackingWedges T g e).card : ℝ)-2 := by
  classical
  let A := liveProposals T g
  let S := offerEdges u
  let H := seedHitChoices T S g
  have hsub : H ⊆ A := Finset.filter_subset _ _
  rw [live_after_eq_nonhit T g hnd u, Finset.card_sdiff_of_subset hsub,
    Nat.cast_sub (Finset.card_le_card hsub)]
  have hL (e : Edge) :
      ((trackingWedges T g e).card:ℝ) = ∑ _t ∈ A.filter (fun t => e∈offerEdges t), (1:ℝ) := by
    have hset : trackingWedges T g e = A.filter (fun t => e∈offerEdges t) := by
      ext t
      simp [trackingWedges,A,liveProposals,mem_offerEdges,and_assoc]
    rw [hset, Finset.sum_const,nsmul_eq_mul,mul_one]
  simp_rw [hL]
  rw [seed_weighted_wedge_sum]
  have hR : (∑ t ∈ A, (targetMultiplicity S t:ℝ)*1) =
      ∑ t ∈ A, ((if touches S.toList t=true then (1:ℝ) else 0)+
          (if t=u then (2:ℝ) else 0)) := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : t=u
    · subst t
      have h3 : targetMultiplicity S u=3 := by simp [targetMultiplicity,S,card_offerEdges]
      norm_num [h3,touches_iff_multiplicity]
    · have hle := distinct_offer_overlap_le_one u t (Ne.symm h)
      change targetMultiplicity S t ≤ 1 at hle
      have hcases : targetMultiplicity S t=0 ∨ targetMultiplicity S t=1 := by omega
      rcases hcases with h0|h1
      · simp [h0,h,touches_iff_multiplicity]
      · simp [h1,h,touches_iff_multiplicity]
  rw [hR, Finset.sum_add_distrib]
  have hH : (∑ t ∈ A, if touches S.toList t=true then (1:ℝ) else 0) = (H.card:ℝ) := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [hH,Finset.sum_eq_single u (by intro t _ ht; simp [ht])
    (by intro h; exact (h hu).elim)]
  simp [A]

/-- Averaging over the actual uniformly selected available triangle gives
the exact BFL triangle-count drift identity. -/
theorem actual_triangle_loss_expectation (T : Finset Offer) (g : Graph)
    (hnd : g.Nodup) (hne : (liveProposals T g).Nonempty) :
    let A := liveProposals T g;
    (∑ u ∈ A, ((A.card:ℝ)-((liveProposals T (removeOffer g u)).card:ℝ)))/(A.card:ℝ) =
      (∑ e ∈ g.toFinset, (((trackingWedges T g e).card:ℝ)^2))/(A.card:ℝ)-2 := by
  classical
  let A := liveProposals T g
  have hA : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hSum : (∑ u ∈ A, ∑ e ∈ offerEdges u, ((trackingWedges T g e).card:ℝ)) =
      ∑ e ∈ g.toFinset, (((trackingWedges T g e).card:ℝ)^2) := by
    have hS (u : Offer) (hu : u ∈ A) : offerEdges u ⊆ g.toFinset := by
      intro e he
      exact List.mem_toFinset.mpr ((eligible_iff_edges.mp (Finset.mem_filter.mp hu).2) e
        ((mem_offerEdges u e).mp he))
    calc
      _ = ∑ u ∈ A, ∑ e ∈ g.toFinset.filter (fun e => e∈offerEdges u),
          ((trackingWedges T g e).card:ℝ) := by
        apply Finset.sum_congr rfl
        intro u hu
        congr 1
        ext e
        simp only [Finset.mem_filter]
        exact ⟨fun he => ⟨hS u hu he,he⟩,And.right⟩
      _ = ∑ e ∈ g.toFinset,
          ∑ u ∈ A.filter (fun u => e∈offerEdges u), ((trackingWedges T g e).card:ℝ) := by
        simp only [Finset.sum_filter]
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e _
        have hs : A.filter (fun t => e∈offerEdges t)=trackingWedges T g e := by
          ext t
          simp [A,liveProposals,trackingWedges,mem_offerEdges,and_assoc]
        rw [hs,Finset.sum_const,nsmul_eq_mul,pow_two]
  change (∑ u ∈ A, ((A.card:ℝ)-((liveProposals T (removeOffer g u)).card:ℝ)))/(A.card:ℝ) = _
  have hS := Finset.sum_congr rfl (fun u hu => triangle_loss_one T g hnd u hu)
  rw [hS,Finset.sum_sub_distrib,hSum,Finset.sum_const,nsmul_eq_mul,sub_div]
  congr 1
  exact mul_div_cancel_left₀ _ hA.ne'


/-- Unnormalized empirical variance of the codegrees of actual live edges. -/
noncomputable def actualTriangleCodegreeVariation (T : Finset Offer) (g : Graph) : ℝ :=
  let m := (g.toFinset.card:ℝ)
  let Q := ((liveProposals T g).card:ℝ)
  ∑ e ∈ g.toFinset, (((trackingWedges T g e).card:ℝ)-3*Q/m)^2

theorem actualTriangleCodegreeVariation_recenter (T : Finset Offer) (g : Graph)
    (hm : g.toFinset.Nonempty) (Y : ℝ) :
    let m := (g.toFinset.card:ℝ);
    let Q := ((liveProposals T g).card:ℝ);
    (∑ e ∈ g.toFinset, (((trackingWedges T g e).card:ℝ)-Y)^2) =
      actualTriangleCodegreeVariation T g + m*(3*Q/m-Y)^2 := by
  let m := (g.toFinset.card:ℝ)
  let Q := ((liveProposals T g).card:ℝ)
  let μ := 3*Q/m
  let c (e : Edge) := ((trackingWedges T g e).card:ℝ)
  have hmp : 0 < m := by
    change (0:ℝ) < (g.toFinset.card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hm
  have h1 : (∑ e ∈ g.toFinset, c e)=3*Q := liveProposals_card_via_codegrees T g
  have hzero : (∑ e ∈ g.toFinset, (c e-μ))=0 := by
    rw [Finset.sum_sub_distrib,h1,Finset.sum_const,nsmul_eq_mul]
    change 3*Q-m*(3*Q/m)=0
    field_simp [hmp.ne']
    ring
  change (∑ e ∈ g.toFinset, (c e-Y)^2) =
    (∑ e ∈ g.toFinset, (c e-μ)^2) + m*(μ-Y)^2
  calc
    _ = ∑ e ∈ g.toFinset, ((c e-μ)^2 + (2*(μ-Y)*(c e-μ)) + (μ-Y)^2) := by
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hzero,mul_zero,
        add_zero,Finset.sum_const,nsmul_eq_mul]

theorem actualTriangleCodegreeVariation_le (T : Finset Offer) (g : Graph)
    (hm : g.toFinset.Nonempty) (Y Δ : ℝ)
    (h : ∀ e ∈ g.toFinset, |((trackingWedges T g e).card:ℝ)-Y| ≤ Δ) :
    0 ≤ actualTriangleCodegreeVariation T g ∧
      actualTriangleCodegreeVariation T g ≤ (g.toFinset.card:ℝ)*Δ^2 := by
  constructor
  · exact Finset.sum_nonneg (fun e _ => sq_nonneg _)
  have hsum : (∑ e ∈ g.toFinset, (((trackingWedges T g e).card:ℝ)-Y)^2) ≤
        (g.toFinset.card:ℝ)*Δ^2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun e he => by nlinarith [abs_le.mp (h e he)])
  rw [actualTriangleCodegreeVariation_recenter T g hm Y] at hsum
  have hx : 0 ≤ (g.toFinset.card:ℝ)*(3*((liveProposals T g).card:ℝ)/(g.toFinset.card:ℝ)-Y)^2 :=
    by positivity
  linarith only [hsum,hx]

/-- Exact true mean triangle loss above the leading drift is the nonnegative
codegree-variation term and the universal minus-two self correction. -/
theorem actual_triangle_loss_decompose (T : Finset Offer) (g : Graph)
    (hnd : g.Nodup) (hm : g.toFinset.Nonempty) (hne : (liveProposals T g).Nonempty) :
    let A := liveProposals T g;
    let Q := (A.card:ℝ);
    (∑ u ∈ A, (Q-((liveProposals T (removeOffer g u)).card:ℝ)))/Q =
      9*Q/(g.toFinset.card:ℝ)-2+actualTriangleCodegreeVariation T g/Q := by
  let A := liveProposals T g
  let Q := (A.card:ℝ)
  let m := (g.toFinset.card:ℝ)
  have hQ : 0 < Q := by
    change (0:ℝ) < ((liveProposals T g).card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hne
  have hm' : 0 < m := by
    change (0:ℝ) < (g.toFinset.card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hm
  have H := actual_triangle_loss_expectation T g hnd hne
  dsimp only at H
  have hvar := actualTriangleCodegreeVariation_recenter T g hm 0
  dsimp only at hvar
  simp only [sub_zero] at hvar
  dsimp only
  rw [H,hvar,add_div]
  have e : (g.toFinset.card:ℝ)*(3*Q/m)^2/Q = 9*Q/m := by
    change m*(3*Q/m)^2/Q = 9*Q/m
    field_simp [hm'.ne',hQ.ne']
    ring
  change actualTriangleCodegreeVariation T g/Q + m*(3*Q/m)^2/Q-2 =
      9*Q/m-2+actualTriangleCodegreeVariation T g/Q
  rw [e]
  ring


/-- Actual bounded jump at the current live-codegree scale. -/
theorem actual_triangle_loss_range (T : Finset Offer) (g : Graph) (hnd : g.Nodup)
    (u : Offer) (hu : u ∈ liveProposals T g) (U : ℝ)
    (hU : ∀ e ∈ g, ((trackingWedges T g e).card:ℝ) ≤ U) :
    0 ≤ ((liveProposals T g).card:ℝ)-((liveProposals T (removeOffer g u)).card:ℝ) ∧
      ((liveProposals T g).card:ℝ)-((liveProposals T (removeOffer g u)).card:ℝ) ≤ 3*U := by
  have hc : (liveProposals T (removeOffer g u)).card ≤ (liveProposals T g).card :=
    Finset.card_le_card (by rw [live_after_eq_nonhit T g hnd u]; exact Finset.sdiff_subset)
  constructor
  · exact sub_nonneg.mpr (by exact_mod_cast hc)
  rw [triangle_loss_one T g hnd u hu]
  have H : (∑ e ∈ offerEdges u, ((trackingWedges T g e).card:ℝ)) ≤ 3*U := by
    calc
      _ ≤ ∑ _e ∈ offerEdges u, U := Finset.sum_le_sum fun e he =>
        hU e ((eligible_iff_edges.mp (Finset.mem_filter.mp hu).2) e ((mem_offerEdges u e).mp he))
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,card_offerEdges]; norm_num
  linarith only [H]

/-- Mean one-step change of Q/p³. The 2 is the local double-counting
correction, not an assumed Gaussian noise mean. -/
theorem actual_triangle_normalized_drift (T : Finset Offer) (g : Graph)
    (hnd : g.Nodup) (hne : (liveProposals T g).Nonempty)
    (m₀ : ℝ) (hm : 3 < (g.toFinset.card:ℝ)) :
    let A := liveProposals T g;
    let Q := (A.card:ℝ);
    let m := (g.toFinset.card:ℝ);
    let p := m/m₀;
    let p' := (m-3)/m₀;
    (∑ u ∈ A, (((liveProposals T (removeOffer g u)).card:ℝ)/p'^3-Q/p^3))/Q =
      (2 - actualTriangleCodegreeVariation T g/Q-(27/m^2-27/m^3)*Q)/p'^3 := by
  let A := liveProposals T g
  let Q := (A.card:ℝ)
  let m := (g.toFinset.card:ℝ)
  let p := m/m₀
  let p' := (m-3)/m₀
  let X (u : Offer) := Q-((liveProposals T (removeOffer g u)).card:ℝ)
  let b := (9/m-27/m^2+27/m^3)*Q
  have hQ : 0 < Q := by
    change (0:ℝ) < ((liveProposals T g).card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hne
  have hm' : 0 < m-3 := by linarith
  have hmp : 0 < m := by linarith
  have hm0 : g.toFinset.Nonempty := Finset.card_pos.mp (by exact_mod_cast (show (0:ℝ) < (g.toFinset.card:ℝ) from hmp))
  have hstep (u : Offer) : ((liveProposals T (removeOffer g u)).card:ℝ)/p'^3-Q/p^3 =
      (b-X u)/p'^3 := by
    dsimp [p,p',b,X]
    field_simp [hmp.ne',hm'.ne']
    ring
  change (∑ u ∈ A, (((liveProposals T (removeOffer g u)).card:ℝ)/p'^3-Q/p^3))/Q =
      (2-actualTriangleCodegreeVariation T g/Q-(27/m^2-27/m^3)*Q)/p'^3
  simp_rw [hstep]
  rw [←Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,div_right_comm,
    sub_div,show ((A.card:ℝ)*b)/Q=b by exact mul_div_cancel_left₀ _ hQ.ne']
  have H := actual_triangle_loss_decompose T g hnd hm0 hne
  change (∑ u ∈ A, X u)/Q = 9*Q/m-2+actualTriangleCodegreeVariation T g/Q at H
  rw [H]
  dsimp [b]
  ring

end JSP960.RemovalTerminalLaw
