module

public import BookJointSurvivalSharedCutMargins
@[expose] public section

/-! The exact remaining pre-prefix graph conditions used by the
two-book upper, after eliminating its scalar and physical addressing
hypotheses. The wheel data here are at the shared accepted index. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival.IntegerCut Filter
open scoped Topology
noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem incidence_live_eq_tracking (T : Finset Offer) (G : Graph) (e : Edge) :
    incidence (liveProposals T G) e = trackingWedges T G e := by
  ext t
  simp [incidence,liveProposals,trackingWedges,mem_faceEdges,and_assoc]

theorem incidence_eq_edgeHitChoices (T : Finset Offer) (e : Edge) :
    incidence T e = edgeHitChoices T e := by
  ext t
  simp [incidence,edgeHitChoices,mem_faceEdges]

theorem live_incidence_of_absent (T : Finset Offer) (G : Graph) (e : Edge)
    (he : e ∉ G.toFinset) : incidence (liveProposals T G) e = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hE,hF⟩ := Finset.mem_filter.mp ht
  exact he (List.mem_toFinset.mpr ((eligible_iff_edges.mp (Finset.mem_filter.mp hE).2) e (mem_faceEdges.mp hF)))

structure CommonCutGraphData (n R cap steps : ℕ) (u d δ m₀ ell : ℝ)
    (T : Finset Offer) (g : Graph) (good : ℕ → Graph → Prop) : Prop where
  startNodup : g.Nodup
  fullSize : T.card ≤ n^3
  startLabel : ∀ e ∈ g.toFinset, e.1 < e.2 ∧ e.2 < n
  spread : InducedSpreadTracker T good cap steps n m₀ δ ell
  terminalPool : ∀ G, good steps G → ∀ t, Eligible G t → t ∈ T
  terminalLabels : ∀ G, good steps G → ∀ e ∈ G.toFinset, e.2 < n
  wheelCounts : ∀ G, good steps G → ∀ x : GraphVertex G, ∀ b : ℕ, b+3 ≤ R →
    ((motifLive (Finset.univ : Finset (WheelEmbedding n b x.1)) wheelRequired G).card:ℝ) ≤
      (1+(n:ℝ)^(-u))*d^(b+3)

set_option maxHeartbeats 1000000 in
theorem shared_cut_tracker_from_common_graph_data {c u : ℝ} (hc : 0 < c)
    (hu : 0 < u) (huThin : u ≤ sharedCutEta)
    (δ : ℕ → ℝ) (hδ : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n ∧ δ n ≤ (n:ℝ)^(-u))
    (j k : ℕ) (hj : 3 ≤ 2^(j+1))
    (hj' : 1 ≤ (2*sharedCutEta)*((2^j-1:ℕ):ℝ))
    (hk : 8 ≤ (u/(2*((2^(j+1):ℕ):ℝ)))*(k:ℝ))
    (T : ℕ → Finset Offer) (g : ℕ → Graph) (good : ℕ → ℕ → Graph → Prop)
    (hGraph : ∀ᶠ n : ℕ in atTop, CommonCutGraphData n (2^(j+1))
      (bookSupportCap (sharedUpperRoots c n) 4 (sharedUpperDepth n)) (lowerCommonSteps n)
      u (lowerCommonD n) (δ n) (lowerCommonM₀ n) (lowerCommonEll n) (T n) (g n) (good n)) :
    ∀ᶠ n : ℕ in atTop,
      PaddedLoggedUpperTracker n (sharedUpperRoots c n) 4 (sharedUpperDepth n) (sharedUpperDepth n)
        (sharedUpperRows n) (sharedUpperCandidates n) (lowerCommonSteps n)
        u (lowerCommonD n) (δ n) ((n:ℝ)^(u/16)) (lowerCommonM₀ n) (lowerCommonEll n)
        (T n) (g n) (good n) := by
  classical
  have hWheel := eventually_wheels_to_base_semigroup j k hu (show u ≤ 2*sharedCutEta from
    by have hh := sharedCutEta_lower_admissible.1; linarith) hj hj' hk
  have hData := shared_cut_pure_tracker_margins hc hu huThin δ hδ
  filter_upwards [hWheel,hData,hGraph,eventually_ge_atTop (12:ℕ)] with n hW hM hG hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hu₀ : 0 ≤ u := hu.le
  have hηcap : (n:ℝ)^(-u) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by linarith)
  have hDlo : (n:ℝ)^(2*sharedCutEta) ≤ lowerCommonD n :=
    (integer_cut_polynomial_corridor sharedCutEta_lower_admissible.1.le
      (by norm_num [sharedCutEta]) hn).2.2.1
  have hd : 0 < lowerCommonD n := (Real.rpow_pos_of_pos hn' _).trans_le hDlo
  refine ⟨hG.startNodup,hM.hD,hM.hB,by omega,hM.hdlo,hM.hdhi,hM.hδ₀,hM.hδ,
    Real.rpow_nonneg hn'.le _,le_rfl,hM.hPaid,hM.hCut,hM.hMass,rfl,hM.hEll,hM.hSmall,hG.spread,
    hG.startLabel,?_⟩
  intro G hGood
  let O := liveProposals (T n) G
  let d := lowerCommonD n
  have hT : O ⊆ T n := Finset.filter_subset _ _
  have hCard : O.card ≤ sharedUpperCandidates n := (Finset.card_le_card hT).trans hG.fullSize
  have hstate := hG.spread.point _ G hGood
  rcases hstate with ⟨_,_,_,hne,hOrd,hRows,_⟩
  have hCount (e : Edge) (he : e ∈ G.toFinset) :
      |((incidence O e).card:ℝ)-d| ≤ δ n*d := by
    obtain ⟨hl,hu'⟩ := hRows e (List.mem_toFinset.mp he)
    change (1-δ n)*d ≤ ((trackingWedges (T n) G e).card:ℝ) at hl
    change ((trackingWedges (T n) G e).card:ℝ) ≤ (1+δ n)*d at hu'
    rw [incidence_live_eq_tracking]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hRow (e : Edge) : (incidence O e).card ≤ sharedUpperRows n := by
    by_cases he : e ∈ G.toFinset
    · have h := (abs_le.mp (hCount e he)).2
      have hdel := mul_le_mul_of_nonneg_right hM.hδ₁ hd.le
      have hh : ((incidence O e).card:ℝ) ≤ 2*d := by linarith only [h,hdel]
      exact_mod_cast hh.trans (Nat.le_ceil _)
    · rw [live_incidence_of_absent (T n) G e he]
      simp
  let hw : ∀ a ∈ O, Eligible G a := fun a ha => (Finset.mem_filter.mp ha).2
  have hInc : ∀ e ∈ G.toFinset, |((edgeHitChoices O e).card:ℝ)-d| ≤ δ n*d :=
    by
      intro e he
      rw [← incidence_eq_edgeHitChoices]
      exact hCount e he
  have hOrd' : ∀ e ∈ G.toFinset, e.1 < e.2 := fun e he => hOrd e (List.mem_toFinset.mp he)
  obtain ⟨z,hz⟩ := hne
  have hLow (v : GraphVertex G) (b : ℕ) (hb : b+3 < 2^(j+1)) :
      ((motifLive (Finset.univ : Finset (WheelEmbedding n b v.1)) wheelRequired G).card:ℝ) ≤ 2*d^(b+3) := by
    exact (hG.wheelCounts G hGood v b hb.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hTop (v : GraphVertex G) :
      ((motifLive (Finset.univ : Finset (WheelEmbedding n (2^(j+1)-3) v.1))
          wheelRequired G).card:ℝ) ≤ (1+(n:ℝ)^(-u))*d^(2^(j+1)) := by
    have hK : (2^(j+1)-3)+3 = 2^(j+1) := Nat.sub_add_cancel hj
    have h := hG.wheelCounts G hGood v (2^(j+1)-3) hK.le
    change _ ≤ (1+(n:ℝ)^(-u))*d^((2^(j+1)-3:ℕ)+3) at h
    rw [hK] at h
    exact h
  have hOp := hW G O hw d (δ n) ((n:ℝ)^(-u)) hDlo hM.hdhi hM.hδ₀ hM.hδ le_rfl
    (fun t ht => Finset.mem_filter.mpr ⟨hG.terminalPool G hGood t ht,ht⟩) hOrd'
    (hG.terminalLabels G hGood) hInc hLow hTop ⟨z,hz⟩
  exact ⟨hCard,hRow,hOp,fun e => hCount e.val e.property⟩

end JSP960.BookJointSurvival.Timeline

