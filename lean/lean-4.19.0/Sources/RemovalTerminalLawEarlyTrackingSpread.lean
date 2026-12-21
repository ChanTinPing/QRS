module

public import RemovalTerminalLawEarlyTrackingMartingale
@[expose] public section

/-! Relative seed spread upper bound on a common good prefix of the
unprotected accepted triangle-removal chain. -/
namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

/-- Mass of paths which reach the requested accepted index, preserve all
    seed edges, and remain inside one common past-measurable graph guard.
    The transition is the genuine unprotected uniform live triangle kernel. -/
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

noncomputable def guardedSeedSurvival (T : Finset Offer) (F : Finset Edge)
    (good : ℕ → Graph → Prop) : ℕ → ℕ → Graph → ℝ
  | 0,i,g => if good i g ∧ (∀ e ∈ F, e ∈ g) then 1 else 0
  | n+1,i,g => if good i g ∧ (∀ e ∈ F, e ∈ g) then
      (∑ u ∈ liveProposals T g, guardedSeedSurvival T F good n (i+1) (removeOffer g u)) /
        (liveProposals T g).card
      else 0

theorem guardedSeedSurvival_failed (T : Finset Offer) (F : Finset Edge)
    (good : ℕ → Graph → Prop) (n i : ℕ) (g : Graph)
    (h : ¬(good i g ∧ ∀ e ∈ F, e ∈ g)) :
    guardedSeedSurvival T F good n i g = 0 := by
  cases n <;> rw [guardedSeedSurvival, ite_eq_right h]

noncomputable def seedHitChoices (T : Finset Offer) (F : Finset Edge) (g : Graph) : Finset Offer :=
  (liveProposals T g).filter fun u => touches F.toList u = true

theorem seedHitKills (T : Finset Offer) (F : Finset Edge) (g : Graph) (hg : g.Nodup)
    (u : Offer) (hu : u ∈ seedHitChoices T F g) :
    ¬∀ e ∈ F, e ∈ removeOffer g u := by
  obtain ⟨e,he,hm⟩ := touches_iff.mp (Finset.mem_filter.mp hu).2
  exact fun h => not_mem_remove_of_touched hg he (h e (Finset.mem_toList.mp hm))

theorem seedHit_card_lower (T : Finset Offer) (F : Finset Edge)
    (hF : ∀ t, ¬offerEdges t ⊆ F) (g : Graph) :
    (∑ e ∈ F, ((trackingWedges T g e).card : ℝ)) - (F.card.choose 2 : ℝ) ≤
      ((seedHitChoices T F g).card : ℝ) := by
  classical
  let A := liveProposals T g
  have hh (e : Edge) : ((trackingWedges T g e).card : ℝ) =
      ∑ _ ∈ A.filter (fun t => e ∈ offerEdges t), (1:ℝ) := by
    have hs : trackingWedges T g e = A.filter (fun t => e ∈ offerEdges t) := by
      ext t
      simp [trackingWedges,liveProposals,A,mem_offerEdges,and_assoc]
    rw [hs,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp_rw [hh]
  rw [triangleFree_hazard_decomposition F hF]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  have hc : (((A.filter fun t => targetMultiplicity F t = 2).card : ℕ) : ℝ) ≤ (F.card.choose 2 : ℝ) := by
    exact_mod_cast doubleCharge_card_le F A
  change (((seedHitChoices T F g).card : ℝ) +
    ((A.filter fun t => targetMultiplicity F t = 2).card : ℝ)) - (F.card.choose 2 : ℝ) ≤ _
  linarith

/-- A lower one-step hit bound on every good, seed-present state gives the
    pathwise stopped product upper bound. Failure of the guard contributes
    zero mass, rather than an unweighted error at a rare scale. -/
theorem guardedSeedSurvival_exp_bound (T : Finset Offer) (F : Finset Edge)
    (good : ℕ → Graph → Prop) (b : ℕ → ℝ)
    (hnodup : ∀ i g, good i g → g.Nodup)
    (hstep : ∀ i g, good i g → (∀ e ∈ F, e ∈ g) → (liveProposals T g).Nonempty →
      b i ≤ ((seedHitChoices T F g).card:ℝ)/((liveProposals T g).card:ℝ))
    (n i : ℕ) (g : Graph) :
    guardedSeedSurvival T F good n i g ≤ Real.exp (-(∑ j ∈ Finset.range n, b (i+j))) := by
  classical
  induction n generalizing i g with
  | zero =>
    rw [guardedSeedSurvival, Finset.range_zero, Finset.sum_empty, neg_zero, Real.exp_zero]
    split <;> norm_num
  | succ n ih =>
    by_cases hh : good i g ∧ ∀ e ∈ F, e ∈ g
    · let A := liveProposals T g
      let K := seedHitChoices T F g
      let c := Real.exp (-(∑ j ∈ Finset.range n, b (i+1+j)))
      have hc : 0 < c := Real.exp_pos _
      have hle : K ⊆ A := Finset.filter_subset _ _
      have hsum : (∑ u ∈ A, guardedSeedSurvival T F good n (i+1) (removeOffer g u)) ≤
          ((A \ K).card:ℝ)*c := by
        have hzero (u : Offer) (hu : u ∈ K) :
            guardedSeedSurvival T F good n (i+1) (removeOffer g u) = 0 :=
          guardedSeedSurvival_failed T F good _ _ _ fun h =>
            seedHitKills T F g (hnodup i g hh.1) u hu h.2
        have hp : (∑ u ∈ A, guardedSeedSurvival T F good n (i+1) (removeOffer g u)) =
            ∑ u ∈ A \ K, guardedSeedSurvival T F good n (i+1) (removeOffer g u) := by
          refine (Finset.sum_subset (Finset.sdiff_subset) fun u hu hnu => ?_).symm
          have hk : u ∈ K := by
            by_cases hnot : u ∈ K
            · exact hnot
            · exact (hnu (Finset.mem_sdiff.mpr ⟨hu,hnot⟩)).elim
          exact hzero u hk
        rw [hp]
        calc
          _ ≤ ∑ _ ∈ A \ K, c := Finset.sum_le_sum fun u _ => ih (i+1) (removeOffer g u)
          _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
      rw [guardedSeedSurvival, ite_eq_left hh]
      change (∑ u ∈ A, guardedSeedSurvival T F good n (i+1) (removeOffer g u))/A.card ≤ _
      by_cases ha : A.Nonempty
      · have hApos : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ha
        have hcK : K.card ≤ A.card := Finset.card_le_card hle
        have hdiv := div_le_div_of_nonneg_right hsum hApos.le
        rw [Finset.card_sdiff_of_subset hle, Nat.cast_sub hcK] at hdiv
        apply hdiv.trans
        have hx : ((A.card:ℝ)-(K.card:ℝ))*c/A.card = (1-(K.card:ℝ)/A.card)*c := by
          field_simp [hApos.ne']
        rw [hx]
        calc
          _ ≤ (1-b i)*c :=
            mul_le_mul_of_nonneg_right (sub_le_sub_left (hstep i g hh.1 hh.2 ha) 1) hc.le
          _ ≤ Real.exp (-b i)*c := mul_le_mul_of_nonneg_right
            (by simpa [add_comm, sub_eq_add_neg] using Real.add_one_le_exp (-b i)) hc.le
          _ = _ := by
            rw [Finset.sum_range_succ', ← Real.exp_add]
            congr 1
            ring
      · have hempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha
        simp [hempty, Real.exp_nonneg]
    · rw [guardedSeedSurvival_failed T F good _ _ _ hh]
      exact Real.exp_nonneg _


/-- Across different canonical triangles, an unordered pair of seed edges
    can be charged at most once. This includes template triangles with
    three seed edges, and is not a triangle-free approximation. -/
theorem seed_pair_overlaps_le (F : Finset Edge) (A : Finset Offer) :
    (∑ t ∈ A, (targetMultiplicity F t).choose 2) ≤ F.card.choose 2 := by
  classical
  let f (t : Offer) := (offerEdges t ∩ F).powersetCard 2
  have hd : (↑A : Set Offer).PairwiseDisjoint f := by
    intro t _ u _ hne
    refine Finset.disjoint_left.mpr fun q hqt hqu => hne ?_
    obtain ⟨ht, hc⟩ := Finset.mem_powersetCard.mp hqt
    obtain ⟨hu, _⟩ := Finset.mem_powersetCard.mp hqu
    obtain ⟨e,k,hek,h⟩ := Finset.card_eq_two.mp hc
    have hq₁ : e ∈ q := by simp [h]
    have hq₂ : k ∈ q := by simp [h]
    exact offer_eq_of_two_edges hek
      ((mem_offerEdges _ _).mp (Finset.mem_inter.mp (ht hq₁)).1)
      ((mem_offerEdges _ _).mp (Finset.mem_inter.mp (ht hq₂)).1)
      ((mem_offerEdges _ _).mp (Finset.mem_inter.mp (hu hq₁)).1)
      ((mem_offerEdges _ _).mp (Finset.mem_inter.mp (hu hq₂)).1)
  have hsub : A.biUnion f ⊆ F.powersetCard 2 := by
    intro q hq
    obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp hq
    exact Finset.powersetCard_mono Finset.inter_subset_right ht
  have h := Finset.card_le_card hsub
  rw [Finset.card_biUnion hd, Finset.card_powersetCard] at h
  simpa [f,Finset.card_powersetCard,targetMultiplicity] using h

theorem seedHit_card_lower_general (T : Finset Offer) (F : Finset Edge) (g : Graph) :
    (∑ e ∈ F, ((trackingWedges T g e).card : ℝ)) - (F.card.choose 2 : ℝ) ≤
      ((seedHitChoices T F g).card : ℝ) := by
  classical
  let A := liveProposals T g
  have hh (e : Edge) : ((trackingWedges T g e).card : ℝ) =
      ∑ _ ∈ A.filter (fun t => e ∈ offerEdges t), (1:ℝ) := by
    have hs : trackingWedges T g e = A.filter (fun t => e ∈ offerEdges t) := by
      ext t
      simp [trackingWedges,liveProposals,A,mem_offerEdges,and_assoc]
    rw [hs,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp_rw [hh]
  rw [seed_weighted_wedge_sum]
  have hsum : (∑ t ∈ A, (targetMultiplicity F t : ℝ)*1) ≤
      (seedHitChoices T F g).card +
        (∑ t ∈ A, ((targetMultiplicity F t).choose 2 : ℝ)) := by
    have hc : ((seedHitChoices T F g).card : ℝ) =
        ∑ t ∈ A, if touches F.toList t = true then (1:ℝ) else 0 := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      rfl
    rw [hc,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    have hm : targetMultiplicity F t ≤ 3 := by
      unfold targetMultiplicity
      rw [← card_offerEdges t]
      exact Finset.card_le_card Finset.inter_subset_left
    have hz : targetMultiplicity F t = 0 ∨ targetMultiplicity F t = 1 ∨
        targetMultiplicity F t = 2 ∨ targetMultiplicity F t = 3 := by omega
    simp only [touches_iff_multiplicity]
    rcases hz with hz|hz|hz|hz <;> norm_num [hz,Nat.choose_two_right]
  have hp : (∑ t ∈ A, ((targetMultiplicity F t).choose 2 : ℝ)) ≤ (F.card.choose 2 : ℝ) := by
    exact_mod_cast seed_pair_overlaps_le F A
  linarith


/-- On a good state with all seeds present, the actual unprotected next
    triangle hits the template at rate at least (1−ε)·3|F|/m.
    Pair overlaps are paid in hrel; no separate probability of a bad
    history is needed for the stopped upper bound. -/
theorem good_state_seed_hit_relative (T : Finset Offer) (F : Finset Edge) (g : Graph)
    (hseed : ∀ e ∈ F, e ∈ g)
    (hA : (liveProposals T g).Nonempty)
    (hm : g.toFinset.Nonempty) (Y δ ε : ℝ) (hY : 0 < Y) (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hcal : ∀ e ∈ g, (1-δ)*Y ≤ ((trackingWedges T g e).card:ℝ) ∧
      ((trackingWedges T g e).card:ℝ) ≤ (1+δ)*Y)
    (hrel : 2*δ*(F.card:ℝ)*Y + (F.card.choose 2:ℝ) ≤ ε*(F.card:ℝ)*Y) :
    (3*(F.card:ℝ)*(1-ε))/(g.toFinset.card:ℝ) ≤
      ((seedHitChoices T F g).card:ℝ)/((liveProposals T g).card:ℝ) := by
  let A := ((liveProposals T g).card:ℝ)
  let m := (g.toFinset.card:ℝ)
  let r := (F.card:ℝ)
  let k := (F.card.choose 2:ℝ)
  let H := ((seedHitChoices T F g).card:ℝ)
  have ha : 0 < A := by
    change (0:ℝ) < ((liveProposals T g).card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hA
  have hmp : 0 < m := by
    change (0:ℝ) < (g.toFinset.card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hm
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hc : 3*A ≤ m*((1+δ)*Y) := by
    change 3*((liveProposals T g).card:ℝ) ≤ _
    rw [← liveProposals_card_via_codegrees]
    calc
      _ ≤ ∑ _ ∈ g.toFinset, ((1+δ)*Y) :=
        Finset.sum_le_sum fun e he => (hcal e (List.mem_toFinset.mp he)).2
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have hs : r*((1-δ)*Y)-k ≤ H := by
    have hh : r*((1-δ)*Y) ≤ ∑ e ∈ F, ((trackingWedges T g e).card:ℝ) := by
      calc
        _ = ∑ _ ∈ F, ((1-δ)*Y) := by rw [Finset.sum_const,nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun e he => (hcal e (hseed e he)).1
    exact (sub_le_sub_right hh k).trans (seedHit_card_lower_general T F g)
  have hmul := mul_le_mul_of_nonneg_left hc (div_nonneg (mul_nonneg hr (sub_nonneg.mpr hε')) hmp.le)
  have hfact : (r*(1-ε)/m)*(m*((1+δ)*Y)) = r*(1-ε)*((1+δ)*Y) := by
    field_simp [hmp.ne']
  have h1 : r*(1-ε)*((1+δ)*Y) ≤ r*((1-δ)*Y)-k := by
    have he := mul_nonneg (mul_nonneg (mul_nonneg hr hδ) hε) hY.le
    change 2*δ*r*Y+k ≤ ε*r*Y at hrel
    nlinarith [he]
  change (3*r*(1-ε))/m ≤ H/A
  apply (le_div_iff₀ ha).mpr
  calc
    _ = (r*(1-ε)/m)*(3*A) := by ring
    _ ≤ _ := hmul
    _ = _ := hfact
    _ ≤ _ := h1
    _ ≤ _ := hs


/-- Left endpoint sum of reciprocal edge counts. The shift by three is the
    exact finite-grid discretization cost for a triangle-deletion step. -/
theorem stoppedSpread_log_lower (m₀ : ℝ) (n : ℕ)
    (hm : 0 < m₀-3*(n:ℝ)) :
    Real.log (m₀+3)-Real.log (m₀-3*(n:ℝ)+3) ≤
      ∑ i ∈ Finset.range n, 3/(m₀-3*(i:ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < m₀-3*(n:ℝ) := by push_cast at hm; linarith
    let m := m₀-3*(n:ℝ)
    have hnext : m₀-3*((n:ℝ)+1)+3 = m := by dsimp [m]; ring
    have hratio : 0 < (m+3)/m := div_pos (by linarith [hpos]) hpos
    have H := Real.log_le_sub_one_of_pos hratio
    rw [Real.log_div (by linarith [hpos] : m+3 ≠ 0) hpos.ne',
      show (m+3)/m-1 = 3/m by rw [add_div, div_self (show m ≠ 0 from hpos.ne'), add_sub_cancel_left]] at H
    rw [Finset.sum_range_succ, Nat.cast_succ,hnext]
    have hh := ih hpos
    change Real.log (m₀+3)-Real.log (m+3) ≤ _ at hh
    linarith

/-- Explicit stopped relative upper estimate for the common good prefix.
    Its only tracking input is the one supplied by the paper: the genuine
    unprotected codegrees at reached good states, uniformly enough that
    the per-step comparison error ε has ε·|F|·log(1/p)=o(1). -/
theorem guarded_seed_spread_upper (T : Finset Offer) (F : Finset Edge)
    (good : ℕ → Graph → Prop) (g : Graph) (m₀ ε : ℝ) (n : ℕ)
    (hm : 0 < m₀-3*(n:ℝ)) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hgood : ∀ i G, good i G → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
      ∃ Y δ : ℝ, 0 < Y ∧ 0 ≤ δ ∧
        (∀ e ∈ G, (1-δ)*Y ≤ ((trackingWedges T G e).card:ℝ) ∧
          ((trackingWedges T G e).card:ℝ) ≤ (1+δ)*Y) ∧
        2*δ*(F.card:ℝ)*Y+(F.card.choose 2:ℝ) ≤ ε*(F.card:ℝ)*Y) :
    let p := (m₀-3*(n:ℝ))/m₀;
    guardedSeedSurvival T F good n 0 g ≤
      p ^ F.card * Real.exp
        ((F.card:ℝ)* (ε*(Real.log m₀-Real.log (m₀-3*(n:ℝ)))+
          3/(m₀-3*(n:ℝ)))) := by
  let m := m₀-3*(n:ℝ)
  let r := (F.card:ℝ)
  let p := m/m₀
  let b (i : ℕ) := 3*r*(1-ε)/(m₀-3*(i:ℝ))
  have h0 : 0 < m₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hmp : 0 < m := hm
  have hp : 0 < p := div_pos hmp h0
  have hh := guardedSeedSurvival_exp_bound T F good b
    (fun i G h => (hgood i G h).1) ?_ n 0 g
  · apply hh.trans
    have hs : (∑ j ∈ Finset.range n, b (0+j)) =
        (r*(1-ε))*∑ j ∈ Finset.range n, 3/(m₀-3*(j:ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Nat.zero_add,b]
      ring
    have hsum := stoppedSpread_log_lower m₀ n hm
    rw [hs]
    have hh1 := mul_le_mul_of_nonneg_left hsum
      (mul_nonneg ((Nat.cast_nonneg F.card)) (sub_nonneg.mpr hε'))
    have hj : Real.log (m₀+3)-Real.log (m+3) ≥ Real.log m₀-Real.log m-3/m := by
      have hratio : 0 < (m+3)/m := div_pos (by linarith [hmp]) hmp
      have h := Real.log_le_sub_one_of_pos hratio
      rw [Real.log_div (by linarith [hmp] : m+3 ≠ 0) hmp.ne',
        show (m+3)/m-1 = 3/m by rw [add_div, div_self (show m ≠ 0 from hmp.ne'), add_sub_cancel_left]] at h
      have h0' := Real.log_le_log h0 (show m₀ ≤ m₀+3 by linarith)
      linarith
    have hκ := mul_le_mul_of_nonneg_left hj (mul_nonneg ((Nat.cast_nonneg F.card)) (sub_nonneg.mpr hε'))
    have hsmall : 0 ≤ r*ε*(3/m) := by positivity
    have hlog : Real.log (p^F.card) = -r*(Real.log m₀-Real.log m) := by
      rw [Real.log_pow, show p=m/m₀ by rfl, Real.log_div hmp.ne' h0.ne']
      dsimp [r]
      ring
    change _ ≤ p^F.card * Real.exp (r*(ε*(Real.log m₀-Real.log m)+3/m))
    rw [← Real.exp_log (pow_pos hp _), ← Real.exp_add, hlog]
    apply Real.exp_le_exp.mpr
    change Real.log (m₀+3)-Real.log (m+3) ≤ _ at hsum
    change r*(1-ε)*(Real.log (m₀+3)-Real.log (m+3)) ≤ _ at hh1
    linarith [hκ,hsmall]
  · intro i G hg hs ha
    obtain ⟨_,he,hn,Y,δ,hY,hδ,hcal,hrel⟩ := hgood i G hg
    unfold b
    rw [← he]
    exact good_state_seed_hit_relative T F G hs ha hn Y δ ε hY hδ hε hε' hcal hrel

/-- Exact sum of the overlapping live seed-edge pairs in the current graph. -/
noncomputable def liveSeedOverlap (T : Finset Offer) (F : Finset Edge) (g : Graph) : ℕ :=
  ∑ t ∈ liveProposals T g, (targetMultiplicity F t).choose 2

theorem seedHit_card_lower_liveOverlap (T : Finset Offer) (F : Finset Edge) (g : Graph) :
    (∑ e ∈ F, ((trackingWedges T g e).card : ℝ)) - (∑ t ∈ liveProposals T g, ((targetMultiplicity F t).choose 2 : ℝ)) ≤
      ((seedHitChoices T F g).card : ℝ) := by
  classical
  let A := liveProposals T g
  have hh (e : Edge) : ((trackingWedges T g e).card : ℝ) =
      ∑ _ ∈ A.filter (fun t => e ∈ offerEdges t), (1:ℝ) := by
    have hs : trackingWedges T g e = A.filter (fun t => e ∈ offerEdges t) := by
      ext t
      simp [trackingWedges,liveProposals,A,mem_offerEdges,and_assoc]
    rw [hs,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp_rw [hh]
  rw [seed_weighted_wedge_sum]
  have hsum : (∑ t ∈ A, (targetMultiplicity F t : ℝ)*1) ≤
      (seedHitChoices T F g).card +
        (∑ t ∈ A, ((targetMultiplicity F t).choose 2 : ℝ)) := by
    have hc : ((seedHitChoices T F g).card : ℝ) =
        ∑ t ∈ A, if touches F.toList t = true then (1:ℝ) else 0 := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      rfl
    rw [hc,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    have hm : targetMultiplicity F t ≤ 3 := by
      unfold targetMultiplicity
      rw [← card_offerEdges t]
      exact Finset.card_le_card Finset.inter_subset_left
    have hz : targetMultiplicity F t = 0 ∨ targetMultiplicity F t = 1 ∨
        targetMultiplicity F t = 2 ∨ targetMultiplicity F t = 3 := by omega
    simp only [touches_iff_multiplicity]
    rcases hz with hz|hz|hz|hz <;> norm_num [hz,Nat.choose_two_right]
  exact sub_le_iff_le_add.mpr (by simpa [A] using hsum)

theorem good_state_seed_hit_relative_liveOverlap (T : Finset Offer) (F : Finset Edge) (g : Graph)
    (hseed : ∀ e ∈ F, e ∈ g)
    (hA : (liveProposals T g).Nonempty)
    (hm : g.toFinset.Nonempty) (Y δ ε : ℝ) (hY : 0 < Y) (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hcal : ∀ e ∈ g, (1-δ)*Y ≤ ((trackingWedges T g e).card:ℝ) ∧
      ((trackingWedges T g e).card:ℝ) ≤ (1+δ)*Y)
    (hrel : 2*δ*(F.card:ℝ)*Y + (liveSeedOverlap T F g:ℝ) ≤ ε*(F.card:ℝ)*Y) :
    (3*(F.card:ℝ)*(1-ε))/(g.toFinset.card:ℝ) ≤
      ((seedHitChoices T F g).card:ℝ)/((liveProposals T g).card:ℝ) := by
  let A := ((liveProposals T g).card:ℝ)
  let m := (g.toFinset.card:ℝ)
  let r := (F.card:ℝ)
  let k := (liveSeedOverlap T F g:ℝ)
  let H := ((seedHitChoices T F g).card:ℝ)
  have ha : 0 < A := by
    change (0:ℝ) < ((liveProposals T g).card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hA
  have hmp : 0 < m := by
    change (0:ℝ) < (g.toFinset.card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hm
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hc : 3*A ≤ m*((1+δ)*Y) := by
    change 3*((liveProposals T g).card:ℝ) ≤ _
    rw [← liveProposals_card_via_codegrees]
    calc
      _ ≤ ∑ _ ∈ g.toFinset, ((1+δ)*Y) :=
        Finset.sum_le_sum fun e he => (hcal e (List.mem_toFinset.mp he)).2
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have hs : r*((1-δ)*Y)-k ≤ H := by
    have hh : r*((1-δ)*Y) ≤ ∑ e ∈ F, ((trackingWedges T g e).card:ℝ) := by
      calc
        _ = ∑ _ ∈ F, ((1-δ)*Y) := by rw [Finset.sum_const,nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun e he => (hcal e (hseed e he)).1
    exact (sub_le_sub_right hh k).trans (by simpa [H,k,liveSeedOverlap,Nat.cast_sum] using seedHit_card_lower_liveOverlap T F g)
  have hmul := mul_le_mul_of_nonneg_left hc (div_nonneg (mul_nonneg hr (sub_nonneg.mpr hε')) hmp.le)
  have hfact : (r*(1-ε)/m)*(m*((1+δ)*Y)) = r*(1-ε)*((1+δ)*Y) := by
    field_simp [hmp.ne']
  have h1 : r*(1-ε)*((1+δ)*Y) ≤ r*((1-δ)*Y)-k := by
    have he := mul_nonneg (mul_nonneg (mul_nonneg hr hδ) hε) hY.le
    change 2*δ*r*Y+k ≤ ε*r*Y at hrel
    nlinarith [he]
  change (3*r*(1-ε))/m ≤ H/A
  apply (le_div_iff₀ ha).mpr
  calc
    _ = (r*(1-ε)/m)*(3*A) := by ring
    _ ≤ _ := hmul
    _ = _ := hfact
    _ ≤ _ := h1
    _ ≤ _ := hs


theorem guarded_seed_spread_upper_liveOverlap (T : Finset Offer) (F : Finset Edge)
    (good : ℕ → Graph → Prop) (g : Graph) (m₀ ε : ℝ) (n : ℕ)
    (hm : 0 < m₀-3*(n:ℝ)) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hgood : ∀ i G, good i G → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
      ∃ Y δ : ℝ, 0 < Y ∧ 0 ≤ δ ∧
        (∀ e ∈ G, (1-δ)*Y ≤ ((trackingWedges T G e).card:ℝ) ∧
          ((trackingWedges T G e).card:ℝ) ≤ (1+δ)*Y) ∧
        2*δ*(F.card:ℝ)*Y+(liveSeedOverlap T F G:ℝ) ≤ ε*(F.card:ℝ)*Y) :
    let p := (m₀-3*(n:ℝ))/m₀;
    guardedSeedSurvival T F good n 0 g ≤
      p ^ F.card * Real.exp
        ((F.card:ℝ)* (ε*(Real.log m₀-Real.log (m₀-3*(n:ℝ)))+
          3/(m₀-3*(n:ℝ)))) := by
  let m := m₀-3*(n:ℝ)
  let r := (F.card:ℝ)
  let p := m/m₀
  let b (i : ℕ) := 3*r*(1-ε)/(m₀-3*(i:ℝ))
  have h0 : 0 < m₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hmp : 0 < m := hm
  have hp : 0 < p := div_pos hmp h0
  have hh := guardedSeedSurvival_exp_bound T F good b
    (fun i G h => (hgood i G h).1) ?_ n 0 g
  · apply hh.trans
    have hs : (∑ j ∈ Finset.range n, b (0+j)) =
        (r*(1-ε))*∑ j ∈ Finset.range n, 3/(m₀-3*(j:ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Nat.zero_add,b]
      ring
    have hsum := stoppedSpread_log_lower m₀ n hm
    rw [hs]
    have hh1 := mul_le_mul_of_nonneg_left hsum
      (mul_nonneg ((Nat.cast_nonneg F.card)) (sub_nonneg.mpr hε'))
    have hj : Real.log (m₀+3)-Real.log (m+3) ≥ Real.log m₀-Real.log m-3/m := by
      have hratio : 0 < (m+3)/m := div_pos (by linarith [hmp]) hmp
      have h := Real.log_le_sub_one_of_pos hratio
      rw [Real.log_div (by linarith [hmp] : m+3 ≠ 0) hmp.ne',
        show (m+3)/m-1 = 3/m by rw [add_div, div_self (show m ≠ 0 from hmp.ne'), add_sub_cancel_left]] at h
      have h0' := Real.log_le_log h0 (show m₀ ≤ m₀+3 by linarith)
      linarith
    have hκ := mul_le_mul_of_nonneg_left hj (mul_nonneg ((Nat.cast_nonneg F.card)) (sub_nonneg.mpr hε'))
    have hsmall : 0 ≤ r*ε*(3/m) := by positivity
    have hlog : Real.log (p^F.card) = -r*(Real.log m₀-Real.log m) := by
      rw [Real.log_pow, show p=m/m₀ by rfl, Real.log_div hmp.ne' h0.ne']
      dsimp [r]
      ring
    change _ ≤ p^F.card * Real.exp (r*(ε*(Real.log m₀-Real.log m)+3/m))
    rw [← Real.exp_log (pow_pos hp _), ← Real.exp_add, hlog]
    apply Real.exp_le_exp.mpr
    change Real.log (m₀+3)-Real.log (m+3) ≤ _ at hsum
    change r*(1-ε)*(Real.log (m₀+3)-Real.log (m+3)) ≤ _ at hh1
    linarith [hκ,hsmall]
  · intro i G hg hs ha
    obtain ⟨_,he,hn,Y,δ,hY,hδ,hcal,hrel⟩ := hgood i G hg
    unfold b
    rw [← he]
    exact good_state_seed_hit_relative_liveOverlap T F G hs ha hn Y δ ε hY hδ hε hε' hcal hrel


section Link

/-- Edges in the actual graph induced by the seed-neighborhood of a vertex. -/
def seedLinkChords (F : Finset Edge) (g : Graph) (v : ℕ) : Finset Edge :=
  g.toFinset.filter fun e => canonicalEdge v e.1 ∈ F ∧ canonicalEdge v e.2 ∈ F

private def cornerV (t : Offer) (j : Fin 3) : ℕ :=
  if j = 0 then t.a else if j = 1 then t.b else t.c

private def cornerClose (t : Offer) (j : Fin 3) : Edge :=
  if j = 0 then (t.b,t.c) else if j = 1 then (t.a,t.c) else (t.a,t.b)

private theorem corner_geometry (t : Offer) (j : Fin 3) :
    cornerClose t j ∈ t.edges ∧
    canonicalEdge (cornerV t j) (cornerClose t j).1 ∈ t.edges ∧
    canonicalEdge (cornerV t j) (cornerClose t j).2 ∈ t.edges ∧
    canonicalEdge (cornerV t j) (cornerClose t j).1 ≠
      canonicalEdge (cornerV t j) (cornerClose t j).2 := by
  have hab := t.ab.le
  have hbc := t.bc.le
  have hac := (t.ab.trans t.bc).le
  fin_cases j <;> simp [cornerV,cornerClose,Offer.edges,canonicalEdge, min_eq_left hab,
    min_eq_left hbc,min_eq_left hac,min_eq_right hab,min_eq_right hbc,min_eq_right hac,
    max_eq_left hab,max_eq_left hbc,max_eq_left hac,max_eq_right hab,max_eq_right hbc,max_eq_right hac,
    ne_of_lt t.ab,ne_of_lt t.bc]

private theorem cornerV_inj (t : Offer) : Function.Injective (cornerV t) := by
  have hab := t.ab
  have hbc := t.bc
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [cornerV] at h ⊢ <;> omega

private theorem seed_corner_count (F : Finset Edge) (t : Offer) :
    (∑ j : Fin 3, if canonicalEdge (cornerV t j) (cornerClose t j).1 ∈ F ∧
        canonicalEdge (cornerV t j) (cornerClose t j).2 ∈ F then 1 else 0) =
      (targetMultiplicity F t).choose 2 := by
  have hab := ne_of_lt t.ab
  have hbc := ne_of_lt t.bc

  have ht : targetMultiplicity F t = (if (t.a,t.b) ∈ F then 1 else 0) +
      (if (t.b,t.c) ∈ F then 1 else 0) + (if (t.a,t.c) ∈ F then 1 else 0) := by
    unfold targetMultiplicity offerEdges
    simp only [Offer.edges,List.toFinset_cons,List.toFinset_nil,← Finset.filter_mem_eq_inter]
    by_cases hAB : (t.a,t.b) ∈ F <;> by_cases hBC : (t.b,t.c) ∈ F <;>
      by_cases hAC : (t.a,t.c) ∈ F <;>
      simp [Finset.filter_insert,Finset.card_insert_of_notMem,Finset.filter_singleton,
        hAB,hBC,hAC,hab,hbc,Ne.symm hab]
  rw [Fin.sum_univ_three,ht]
  have ab := t.ab.le
  have bc := t.bc.le
  have ac := (t.ab.trans t.bc).le
  simp only [cornerV,cornerClose,show (1:Fin 3) ≠ 0 by decide,
    show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,ite_true,ite_false,
    canonicalEdge,min_eq_left ab,min_eq_left bc,min_eq_left ac,
    min_eq_right ab,min_eq_right bc,min_eq_right ac,max_eq_left ab,max_eq_left bc,
    max_eq_left ac,max_eq_right ab,max_eq_right bc,max_eq_right ac]
  by_cases hAB : (t.a,t.b) ∈ F <;> by_cases hBC : (t.b,t.c) ∈ F <;>
    by_cases hAC : (t.a,t.c) ∈ F <;> norm_num [hAB,hBC,hAC,Nat.choose_two_right]

/-- Realize each pair-overlap as a distinct actual closing chord in one
    seed neighborhood. High per-vertex seed degrees are allowed, since
    it charges induced edge counts in the current graph. -/
theorem liveSeedOverlap_le_linkChords (T : Finset Offer) (F : Finset Edge)
    (g : Graph) (V : Finset ℕ)
    (hV : ∀ x y, canonicalEdge x y ∈ F → x ∈ V) :
    liveSeedOverlap T F g ≤ ∑ v ∈ V, (seedLinkChords F g v).card := by
  classical
  let A := liveProposals T g
  let P (tc : Offer × Fin 3) :=
    canonicalEdge (cornerV tc.1 tc.2) (cornerClose tc.1 tc.2).1 ∈ F ∧
    canonicalEdge (cornerV tc.1 tc.2) (cornerClose tc.1 tc.2).2 ∈ F
  let B := (A ×ˢ (Finset.univ : Finset (Fin 3))).filter P
  have hcard : B.card = liveSeedOverlap T F g := by
    change ((A ×ˢ (Finset.univ : Finset (Fin 3))).filter P).card = _
    rw [Finset.card_filter,Finset.sum_product,liveSeedOverlap]
    exact Finset.sum_congr rfl fun t _ => seed_corner_count F t
  rw [← hcard, ← Finset.card_sigma V (seedLinkChords F g)]
  refine Finset.card_le_card_of_injOn (fun tc : Offer × Fin 3 =>
    (⟨cornerV tc.1 tc.2,cornerClose tc.1 tc.2⟩ : Sigma fun _ : ℕ => Edge)) ?_ ?_
  · rintro ⟨t,j⟩ h
    obtain ⟨ht,hP⟩ := Finset.mem_filter.mp h
    have hE := eligible_iff_edges.mp ((Finset.mem_filter.mp (Finset.mem_product.mp ht).1).2)
    exact Finset.mem_sigma.mpr ⟨hV _ _ hP.1,
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hE _ (corner_geometry t j).1),hP⟩⟩
  · rintro ⟨t,j⟩ _ ⟨u,k⟩ _ h
    have hv := congrArg (fun z : Sigma fun _ : ℕ => Edge => z.1) h
    have hc := congrArg (fun z : Sigma fun _ : ℕ => Edge => z.2) h
    dsimp only at hv hc
    have hG := corner_geometry t j
    have hU := corner_geometry u k
    have heq : t = u := offer_eq_of_two_edges hG.2.2.2 hG.2.1 hG.2.2.1
      (by rw [hv,hc]; exact hU.2.1) (by rw [hv,hc]; exact hU.2.2.1)
    subst u
    rw [cornerV_inj t hv]


def seedNeighborSet (F : Finset Edge) (V : Finset ℕ) (v : ℕ) : Finset ℕ :=
  V.filter fun w => canonicalEdge v w ∈ F

private theorem canonicalEdge_endpoint_injective (v : ℕ) :
    Function.Injective (canonicalEdge v) := by
  intro x y h
  unfold canonicalEdge at h
  have he := Prod.mk.inj h
  by_cases hx : v ≤ x
  · by_cases hy : v ≤ y
    · simpa [min_eq_left hx,max_eq_right hx,min_eq_left hy,max_eq_right hy] using he.2
    · simp [min_eq_left hx,max_eq_right hx,min_eq_right (le_of_not_ge hy),
        max_eq_left (le_of_not_ge hy)] at he
      omega
  · by_cases hy : v ≤ y
    · simp [min_eq_right (le_of_not_ge hx),max_eq_left (le_of_not_ge hx),min_eq_left hy,
        max_eq_right hy] at he
      omega
    · simpa [min_eq_right (le_of_not_ge hx),max_eq_left (le_of_not_ge hx),
        min_eq_right (le_of_not_ge hy),max_eq_left (le_of_not_ge hy)] using he.1

theorem seedNeighborSet_card_incidence (F : Finset Edge) (V : Finset ℕ) (v : ℕ)
    (hF : ∀ e ∈ F, e.1 < e.2 ∧ e.1 ∈ V ∧ e.2 ∈ V) :
    (seedNeighborSet F V v).card = (F.filter (fun e => e.1=v ∨ e.2=v)).card := by
  classical
  have hgon : ∀ w ∈ seedNeighborSet F V v, canonicalEdge v w ∈ F.filter (fun e => e.1=v ∨ e.2=v) := by
    intro w hw
    apply Finset.mem_filter.mpr
    refine ⟨(Finset.mem_filter.mp hw).2, ?_⟩
    by_cases h : v ≤ w
    · exact Or.inl (min_eq_left h)
    · exact Or.inr (max_eq_left (le_of_not_ge h))
  have hsub : ∀ e ∈ F.filter (fun e => e.1=v ∨ e.2=v),
      ∃ w, ∃ _ : w ∈ seedNeighborSet F V v, canonicalEdge v w = e := by
    rintro ⟨a,b⟩ he
    obtain ⟨hf,hx⟩ := Finset.mem_filter.mp he
    obtain ⟨hab,ha,hb⟩ := hF _ hf
    rcases hx with h | h
    · change a = v at h
      subst v
      exact ⟨b,Finset.mem_filter.mpr ⟨hb,by simpa [canonicalEdge,hab.le] using hf⟩,
        by simp [canonicalEdge,hab.le]⟩
    · change b = v at h
      subst v
      exact ⟨a,Finset.mem_filter.mpr ⟨ha,by simpa [canonicalEdge,min_eq_right hab.le,max_eq_left hab.le] using hf⟩,
        by simp [canonicalEdge,min_eq_right hab.le,max_eq_left hab.le]⟩
  exact Finset.card_bij (fun w _ => canonicalEdge v w) hgon
    (fun w _ z _ h => canonicalEdge_endpoint_injective v h) hsub

/-- Seed degree is counted twice, once at each endpoint, with no cap on
    any individual seed degree needed. -/
theorem seedNeighborSet_handshake (F : Finset Edge) (V : Finset ℕ)
    (hF : ∀ e ∈ F, e.1 < e.2 ∧ e.1 ∈ V ∧ e.2 ∈ V) :
    (∑ v ∈ V, (seedNeighborSet F V v).card) = 2*F.card := by
  classical
  simp_rw [seedNeighborSet_card_incidence F V _ hF,Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _ ∈ F, (2:ℕ) := by
      apply Finset.sum_congr rfl
      intro e he
      obtain ⟨hlt,h1,h2⟩ := hF e he
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      have hset : V.filter (fun v => e.1=v ∨ e.2=v) = {e.1,e.2} := by
        ext v
        simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
        constructor
        · rintro ⟨_,h|h⟩
          · exact Or.inl h.symm
          · exact Or.inr h.symm
        · rintro (rfl | rfl)
          · exact ⟨h1,Or.inl rfl⟩
          · exact ⟨h2,Or.inr rfl⟩
      rw [hset, Finset.card_insert_of_notMem (by simp [ne_of_lt hlt]), Finset.card_singleton]
      norm_num
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]; norm_num

/-- The original large-support overlap budget. A uniform induced-edge
    estimate on actual graphs, applied to seed neighborhoods, gives
    O(r(p·|V|+ℓ)) rather than a quadratic global seed-edge bound. -/
theorem liveSeedOverlap_sparse_links (T : Finset Offer) (F : Finset Edge)
    (g : Graph) (V : Finset ℕ)
    (hF : ∀ e ∈ F, e.1 < e.2 ∧ e.1 ∈ V ∧ e.2 ∈ V)
    (p ℓ C : ℝ) (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hlink : ∀ v ∈ V, ((seedLinkChords F g v).card:ℝ) ≤
      C*(p*((seedNeighborSet F V v).card:ℝ)^2 +
        ℓ*((seedNeighborSet F V v).card:ℝ))) :
    (liveSeedOverlap T F g : ℝ) ≤ 2*C*(F.card:ℝ)*(p*(V.card:ℝ)+ℓ) := by
  classical
  have hV (x y : ℕ) (he : canonicalEdge x y ∈ F) : x ∈ V := by
    obtain ⟨_,h1,h2⟩ := hF _ he
    by_cases hxy : x ≤ y
    · simpa [canonicalEdge,min_eq_left hxy] using h1
    · simpa [canonicalEdge,max_eq_left (le_of_not_ge hxy)] using h2
  have h₁ : (liveSeedOverlap T F g:ℝ) ≤
      ∑ v ∈ V, ((seedLinkChords F g v).card:ℝ) := by
    exact_mod_cast liveSeedOverlap_le_linkChords T F g V hV
  apply h₁.trans
  have hhs : (∑ v ∈ V, ((seedNeighborSet F V v).card:ℝ)) = 2*(F.card:ℝ) := by
    exact_mod_cast seedNeighborSet_handshake F V hF
  calc
    _ ≤ ∑ v ∈ V, C*(p*((seedNeighborSet F V v).card:ℝ)^2 + ℓ*((seedNeighborSet F V v).card:ℝ)) :=
      Finset.sum_le_sum hlink
    _ ≤ ∑ v ∈ V, (C*(p*(V.card:ℝ)+ℓ))*((seedNeighborSet F V v).card:ℝ) := by
      apply Finset.sum_le_sum
      intro v _
      have hD : ((seedNeighborSet F V v).card:ℝ) ≤ V.card := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ V)
      have hD0 : 0 ≤ ((seedNeighborSet F V v).card:ℝ) := Nat.cast_nonneg _
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD hD0) hp
      calc
        _ ≤ C*(p*((V.card:ℝ)*((seedNeighborSet F V v).card:ℝ))+
            ℓ*((seedNeighborSet F V v).card:ℝ)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [h]) hC
        _ = _ := by ring
    _ = _ := by rw [← Finset.mul_sum,hhs]; ring


/-- Downstream spread bound for large seed supports on the shared graph
    guard. The input matches the original two-part good-prefix event:
    actual uniform live codegrees, and an induced-edge envelope for
    seed neighborhoods. The template may contain triangles and hubs. -/
theorem guarded_seed_spread_upper_sparse_links (T : Finset Offer) (F : Finset Edge)
    (V : Finset ℕ) (hF : ∀ e ∈ F, e.1 < e.2 ∧ e.1 ∈ V ∧ e.2 ∈ V)
    (good : ℕ → Graph → Prop) (g : Graph) (m₀ ε : ℝ) (n : ℕ)
    (hm : 0 < m₀-3*(n:ℝ)) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hgood : ∀ i G, good i G → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
      ∃ Y δ p ℓ C : ℝ, 0 < Y ∧ 0 ≤ δ ∧ 0 ≤ p ∧ 0 ≤ C ∧
        (∀ e ∈ G, (1-δ)*Y ≤ ((trackingWedges T G e).card:ℝ) ∧
          ((trackingWedges T G e).card:ℝ) ≤ (1+δ)*Y) ∧
        (∀ v ∈ V, ((seedLinkChords F G v).card:ℝ) ≤
          C*(p*((seedNeighborSet F V v).card:ℝ)^2 +
            ℓ*((seedNeighborSet F V v).card:ℝ))) ∧
        2*δ*(F.card:ℝ)*Y+2*C*(F.card:ℝ)*(p*(V.card:ℝ)+ℓ) ≤ ε*(F.card:ℝ)*Y) :
    let p := (m₀-3*(n:ℝ))/m₀;
    guardedSeedSurvival T F good n 0 g ≤
      p ^ F.card * Real.exp
        ((F.card:ℝ)* (ε*(Real.log m₀-Real.log (m₀-3*(n:ℝ)))+
          3/(m₀-3*(n:ℝ)))) := by
  apply guarded_seed_spread_upper_liveOverlap T F good g m₀ ε n hm hε hε'
  intro i G hg
  obtain ⟨hn,he,hne,Y,δ,p,ℓ,C,hY,hδ,hp,hC,hcal,hlink,hrel⟩ := hgood i G hg
  have h := liveSeedOverlap_sparse_links T F G V hF p ℓ C hp hC hlink
  exact ⟨hn,he,hne,Y,δ,hY,hδ,hcal,(add_le_add_right h _).trans hrel⟩

end Link
end JSP960.RemovalTerminalLaw
