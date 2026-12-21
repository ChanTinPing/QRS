module

public import RemovalTerminalLawEarlyTrackingSpread
@[expose] public section

/-! True induced-edge count drift on the same unprotected accepted prefix. -/
namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

noncomputable def inducedTrackCount (F : Finset Edge) (g : Graph) : ℕ :=
  (g.toFinset ∩ F).card

noncomputable def inducedTrackLoss (F : Finset Edge) (t : Offer) : ℕ :=
  (offerEdges t ∩ F).card

theorem inducedTrackLoss_le_three (F : Finset Edge) (t : Offer) :
    inducedTrackLoss F t ≤ 3 :=
  (Finset.card_le_card Finset.inter_subset_left).trans_eq (card_offerEdges t)

/-- Actual loss of any fixed family of tracked edges, not a resampled
    comparison. A choice in the live roster ensures all lost edges were
    live before the deletion. -/
theorem inducedTrackCount_after (F : Finset Edge) (g : Graph) (hg : g.Nodup)
    (t : Offer) (ht : Eligible g t) :
    inducedTrackCount F (removeOffer g t) + inducedTrackLoss F t = inducedTrackCount F g := by
  have hset : (removeOffer g t).toFinset ∩ F = (g.toFinset ∩ F) \ (offerEdges t ∩ F) := by
    ext e
    simp only [Finset.mem_inter,List.mem_toFinset,removed_edge_mem_iff g hg,Finset.mem_sdiff,mem_offerEdges]
    tauto
  have hs : offerEdges t ∩ F ⊆ g.toFinset ∩ F := by
    intro e he
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp he
    exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (eligible_iff_edges.mp ht e
      ((mem_offerEdges t e).mp h1)),h2⟩
  unfold inducedTrackCount inducedTrackLoss
  rw [hset, Finset.card_sdiff_of_subset hs]
  have hh := Finset.card_le_card hs
  omega

/-- Exact one-step loss numerator of the unprotected uniform chain,
    paying each lost internal edge through its actual codegree. -/
theorem inducedTrackLoss_sum (T : Finset Offer) (F : Finset Edge) (g : Graph) :
    (∑ t ∈ liveProposals T g, (inducedTrackLoss F t:ℝ)) =
      ∑ e ∈ (g.toFinset ∩ F), ((trackingWedges T g e).card:ℝ) := by
  classical
  let A := liveProposals T g
  let B := g.toFinset ∩ F
  have hW (e : Edge) : ((trackingWedges T g e).card:ℝ) =
        ∑ _ ∈ A.filter (fun t => e ∈ offerEdges t), (1:ℝ) := by
    have hset : trackingWedges T g e = A.filter (fun t => e ∈ offerEdges t) := by
      ext t
      simp [liveProposals,trackingWedges,A,mem_offerEdges,and_assoc]
    rw [hset,Finset.sum_const,nsmul_eq_mul,mul_one]
  change _ = ∑ e ∈ B, ((trackingWedges T g e).card:ℝ)
  simp_rw [hW]
  rw [seed_weighted_wedge_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hel := eligible_iff_edges.mp (Finset.mem_filter.mp ht).2
  have hset : offerEdges t ∩ F = offerEdges t ∩ B := by
    ext e
    simp only [B,Finset.mem_inter,List.mem_toFinset,mem_offerEdges]
    exact ⟨fun h => ⟨h.1,hel _ h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  simp [inducedTrackLoss,targetMultiplicity,hset]

noncomputable def inducedTrackDrift (T : Finset Offer) (F : Finset Edge) (g : Graph) : ℝ :=
  (∑ t ∈ liveProposals T g, (inducedTrackLoss F t:ℝ)) / (liveProposals T g).card

/-- The exact unprotected drift lies in the ratio of the actual lower and
    upper pair-codegree windows. -/
theorem inducedTrackDrift_relative (T : Finset Offer) (F : Finset Edge)
    (g : Graph) (hm : g.toFinset.Nonempty) (hA : (liveProposals T g).Nonempty)
    (D δ : ℝ) (hD : 0 < D) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (htrack : ∀ e ∈ g, (1-δ)*D ≤ ((trackingWedges T g e).card:ℝ) ∧
      ((trackingWedges T g e).card:ℝ) ≤ (1+δ)*D) :
    let m := (g.toFinset.card:ℝ);
    let Y := (inducedTrackCount F g:ℝ);
    |inducedTrackDrift T F g - 3*Y/m| ≤ 12*δ*Y/m := by
  dsimp only
  let m := (g.toFinset.card:ℝ)
  let A := ((liveProposals T g).card:ℝ)
  let Y := (inducedTrackCount F g:ℝ)
  let L := (1-δ)*D
  let U := (1+δ)*D
  let B := g.toFinset∩F
  let J := ∑ e ∈ B, ((trackingWedges T g e).card:ℝ)
  have hmp : 0 < m := by
    change (0:ℝ)<(g.toFinset.card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hm
  have hap : 0 < A := by
    change (0:ℝ)<((liveProposals T g).card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hA
  have hJlo : Y*L ≤ J := by
    have he : Y*L = ∑ _ ∈ B, L := by
      rw [Finset.sum_const,nsmul_eq_mul]
      rfl
    rw [he]
    exact Finset.sum_le_sum fun e he =>
      (htrack e (List.mem_toFinset.mp (Finset.mem_inter.mp he).1)).1
  have hJhi : J ≤ Y*U := by
    have he : Y*U = ∑ _ ∈ B, U := by
      rw [Finset.sum_const,nsmul_eq_mul]
      rfl
    rw [he]
    exact Finset.sum_le_sum fun e he =>
      (htrack e (List.mem_toFinset.mp (Finset.mem_inter.mp he).1)).2
  have hAlo : m*L ≤ 3*A := by
    change _ ≤ 3*((liveProposals T g).card:ℝ)
    rw [← liveProposals_card_via_codegrees]
    calc
      _ = ∑ _ ∈ g.toFinset, L := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun e he => (htrack e (List.mem_toFinset.mp he)).1
  have hAhi : 3*A ≤ m*U := by
    change 3*((liveProposals T g).card:ℝ) ≤ _
    rw [← liveProposals_card_via_codegrees]
    calc
      _ ≤ ∑ _ ∈ g.toFinset, U := Finset.sum_le_sum fun e he => (htrack e (List.mem_toFinset.mp he)).2
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have hDlow : m*D/2 ≤ 3*A := by
    have hh := mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ 1-δ by linarith)
      (mul_nonneg hmp.le hD.le)
    dsimp [L] at hAlo
    nlinarith
  have hY : 0 ≤ Y := Nat.cast_nonneg _
  have hnum : |m*J-3*A*Y| ≤ 2*m*Y*δ*D := by
    have h1 := mul_le_mul_of_nonneg_left hJlo hmp.le
    have h2 := mul_le_mul_of_nonneg_left hJhi hmp.le
    have h3 := mul_le_mul_of_nonneg_right hAlo hY
    have h4 := mul_le_mul_of_nonneg_right hAhi hY
    dsimp [L,U] at h1 h2 h3 h4
    exact abs_le.mpr ⟨by nlinarith [h1,h4],by nlinarith [h2,h3]⟩
  rw [inducedTrackDrift,inducedTrackLoss_sum]
  change |J/A-3*Y/m| ≤ _
  rw [show J/A-3*Y/m = (m*J-3*A*Y)/(A*m) by field_simp [hap.ne',hmp.ne'],
    abs_div, abs_of_pos (mul_pos hap hmp)]
  apply (div_le_iff₀ (mul_pos hap hmp)).mpr
  apply hnum.trans
  have hbound := mul_le_mul_of_nonneg_right hDlow
    (show 0 ≤ 4*δ*Y by positivity)
  have heq : 12*δ*Y/m*(A*m)=12*δ*Y*A := by field_simp [hmp.ne']
  rw [heq]
  nlinarith


theorem inducedTrack_normalized_step (F : Finset Edge) (g : Graph) (hg : g.Nodup)
    (t : Offer) (ht : Eligible g t) (M : ℝ)
    (hm : 3 < (g.toFinset.card:ℝ)) :
    let m := (g.toFinset.card:ℝ);
    let Y := (inducedTrackCount F g:ℝ);
    let p := m/M;
    let p' := (m-3)/M;
    (inducedTrackCount F (removeOffer g t):ℝ)/p' - Y/p =
      (3*Y/m-(inducedTrackLoss F t:ℝ))/p' := by
  dsimp only
  have hh := inducedTrackCount_after F g hg t ht
  have hh' : (inducedTrackCount F (removeOffer g t):ℝ) + (inducedTrackLoss F t:ℝ) =
      (inducedTrackCount F g:ℝ) := by exact_mod_cast hh
  rw [show (inducedTrackCount F (removeOffer g t):ℝ) =
      (inducedTrackCount F g:ℝ)-(inducedTrackLoss F t:ℝ) by linarith]
  have h0 : (g.toFinset.card:ℝ) ≠ 0 := by linarith
  have h3 : (g.toFinset.card:ℝ)-3 ≠ 0 := by linarith
  field_simp [h0,h3]
  ring

/-- For the actual uniform next live triangle the variance of its lost
    induced edges is at most three times the expected loss. -/
theorem inducedTrackVariance_le (T : Finset Offer) (F : Finset Edge) (g : Graph)
    (hA : (liveProposals T g).Nonempty) :
    (∑ t ∈ liveProposals T g,
      ((inducedTrackLoss F t:ℝ)-inducedTrackDrift T F g)^2) /
      ((liveProposals T g).card:ℝ) ≤ 3*inducedTrackDrift T F g := by
  let A := liveProposals T g
  let n := (A.card:ℝ)
  let X (t : Offer) := (inducedTrackLoss F t:ℝ)
  let d := inducedTrackDrift T F g
  have hn : 0 < n := by
    change (0:ℝ) < ((liveProposals T g).card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hA
  have hmean : ∑ t ∈ A, X t = n*d := by
    dsimp [d,inducedTrackDrift,n,A,X]
    field_simp [hn.ne']
  have hv : (∑ t ∈ A, (X t-d)^2) = (∑ t ∈ A, (X t)^2)-n*d^2 := by
    have hh : (∑ t ∈ A, (X t-d)^2) =
        ∑ t ∈ A, ((X t)^2+(-2*d)*X t+d^2) :=
      Finset.sum_congr rfl (fun t _ => by ring)
    rw [hh,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hmean,
      Finset.sum_const,nsmul_eq_mul]
    change (∑ t ∈ A, X t^2) + -2*d*(n*d)+n*d^2 = _
    ring
  have hs : (∑ t ∈ A, (X t)^2) ≤ 3*(∑ t ∈ A, X t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    have hx : X t ≤ 3 := by
      change (inducedTrackLoss F t:ℝ) ≤ (3:ℝ)
      exact_mod_cast inducedTrackLoss_le_three F t
    simpa [pow_two] using mul_le_mul_of_nonneg_right hx (show 0 ≤ X t by positivity)
  change (∑ t ∈ A, (X t-d)^2)/n ≤ 3*d
  apply (div_le_iff₀ hn).mpr
  rw [hv,hmean] at *
  nlinarith [mul_nonneg hn.le (sq_nonneg d)]

/-- The real normalized drift and variance bounds for the fixed set's
    e_G(X)/p observable. The original common guard still requires a
    stopped multi-step concentration argument for these variables. -/
theorem inducedTrack_normalized_local_bounds (T : Finset Offer) (F : Finset Edge) (g : Graph)
    (hm : g.toFinset.Nonempty) (hA : (liveProposals T g).Nonempty)
    (D δ M : ℝ) (hD : 0 < D) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hM : 0 < M)
    (hm3 : 3 < (g.toFinset.card:ℝ))
    (htrack : ∀ e ∈ g, (1-δ)*D ≤ ((trackingWedges T g e).card:ℝ) ∧
      ((trackingWedges T g e).card:ℝ) ≤ (1+δ)*D) :
    let m := (g.toFinset.card:ℝ);
    let Y := (inducedTrackCount F g:ℝ);
    let p' := (m-3)/M;
    let d := inducedTrackDrift T F g;
    |(3*Y/m-d)/p'| ≤ 12*δ*Y/(m*p') ∧
      (((∑ t ∈ liveProposals T g, ((inducedTrackLoss F t:ℝ)-d)^2) /
            ((liveProposals T g).card:ℝ))/p'^2) ≤ 27*Y/(m*p'^2) := by
  dsimp only
  let m := (g.toFinset.card:ℝ)
  let Y := (inducedTrackCount F g:ℝ)
  let p' := (m-3)/M
  let d := inducedTrackDrift T F g
  have hp : 0 < p' := div_pos (by dsimp [m]; linarith) hM
  have hd := inducedTrackDrift_relative T F g hm hA D δ hD hδ hδ' htrack
  have hvar := inducedTrackVariance_le T F g hA
  have hdn : d ≤ 9*Y/m := by
    have hd1 := (abs_le.mp hd).2
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have hY := (show 0 ≤ Y by positivity)
    have h1 := mul_le_mul_of_nonneg_right hδ' hY
    change d-3*Y/m ≤ 12*δ*Y/m at hd1
    have h2 : 12*δ*Y/m ≤ 6*Y/m := div_le_div_of_nonneg_right (by nlinarith [h1]) hm0
    have heq : 3*Y/m+6*Y/m = 9*Y/m := by ring
    linarith [heq]
  constructor
  · change |(3*Y/m-d)/p'| ≤ _
    rw [abs_div,abs_of_pos hp,abs_sub_comm,← div_div]
    exact div_le_div_of_nonneg_right hd hp.le
  · change _ ≤ 27*Y/(m*p'^2)
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hh := mul_le_mul_of_nonneg_left hdn (show (0:ℝ) ≤ 3 by norm_num)
    exact hvar.trans (hh.trans_eq (by ring))


set_option maxHeartbeats 1000000 in
/-- Scalar version of the finite kernel MGF bound where the observed
    decrement is the number of edges inside a fixed test set. -/
theorem bounded_three_average_mgf {I : Type*} (A : Finset I) (hA : A.Nonempty)
    (X : I → ℝ) (hX : ∀ u ∈ A, 0 ≤ X u ∧ X u ≤ 3) (θ : ℝ) :
    let d := (∑ u ∈ A, X u)/(A.card:ℝ);
    (∑ u ∈ A, Real.exp (θ*(X u-d)))/(A.card:ℝ) ≤
      Real.exp (trackedPsi θ*d) := by
  dsimp only
  rw [trackedPsi,mul_comm (3:ℝ) θ]
  let n := (A.card : ℝ)
  let d := (∑ u ∈ A, X u) / n
  let c := (Real.exp (θ * 3) - 1) / 3
  have hn : 0 < n := by
    change (0 : ℝ) < (A.card : ℝ)
    exact_mod_cast Finset.card_pos.mpr hA
  change (∑ u ∈ A, Real.exp (θ * (X u - d))) / n ≤ Real.exp ((c-θ)*d)
  have he (u : I) (hu : u ∈ A) : Real.exp (θ * X u) ≤ 1 + c * X u := by
    obtain ⟨hx0,hx3⟩ := hX u hu
    have hf := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (θ*3))
      (show 0 ≤ 1 - X u / 3 by linarith) (show 0 ≤ X u / 3 by linarith)
      (show (1-X u/3) + X u/3 = 1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hf
    have ha : X u / 3 * (θ * 3) = θ * X u := by ring
    rw [ha] at hf
    exact hf.trans_eq (by dsimp [c]; ring)
  have hs := Finset.sum_le_sum (s := A) he
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  have hs' : (∑ u ∈ A, Real.exp (θ * X u)) / n ≤ 1 + c * d := by
    apply (div_le_iff₀ hn).mpr
    have heq : (1+c*d)*n = n+c*(∑ u ∈ A, X u) := by
      dsimp only [d]
      rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hn.ne']
    rw [heq]
    exact hs
  have hf :
      (∑ u ∈ A, Real.exp (θ * (X u - d))) / n =
        Real.exp (-θ*d) * ((∑ u ∈ A, Real.exp (θ * X u)) / n) := by
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hf]
  apply (mul_le_mul_of_nonneg_left (hs'.trans (by simpa [add_comm] using Real.add_one_le_exp (c*d)))
    (Real.exp_nonneg _)).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

/-- Same fixed test set in the actual unprotected process. The normalized
    centered increment has the same exponential bound at the scaled
    argument −θ/p'. -/
theorem induced_normalized_centered_mgf (T : Finset Offer) (F : Finset Edge)
    (g : Graph) (hA : (liveProposals T g).Nonempty) (p' θ : ℝ) :
    (∑ t ∈ liveProposals T g,
      Real.exp (θ*((inducedTrackDrift T F g-(inducedTrackLoss F t:ℝ))/p'))) /
      ((liveProposals T g).card:ℝ) ≤ Real.exp (trackedPsi (-θ/p')*inducedTrackDrift T F g) := by
  have h := bounded_three_average_mgf (liveProposals T g) hA
    (fun t => (inducedTrackLoss F t:ℝ)) (fun t _ => ⟨Nat.cast_nonneg _,by

      exact_mod_cast inducedTrackLoss_le_three F t⟩) (-θ/p')
  change (∑ t ∈ liveProposals T g,
      Real.exp ((-θ/p')*((inducedTrackLoss F t:ℝ)-inducedTrackDrift T F g))) /
      ((liveProposals T g).card:ℝ) ≤ _ at h
  have hf (t : Offer) :
      θ*((inducedTrackDrift T F g-(inducedTrackLoss F t:ℝ))/p') =
        (-θ/p')*((inducedTrackLoss F t:ℝ)-inducedTrackDrift T F g) := by ring
  simp_rw [hf]
  exact h


/-- Summing inverse-squared edge counts pays the reciprocal final
    density, not the square of that reciprocal times the full horizon. -/
theorem induced_reciprocal_square_sum (m₀ : ℝ) (n : ℕ)
    (hm : 3 ≤ m₀-3*(n:ℝ)) :
    (∑ i ∈ Finset.range n, 1/(m₀-3*((i+1:ℕ):ℝ))^2) ≤
      (2/3)*(1/(m₀-3*(n:ℝ))-1/m₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let m := m₀-3*((n+1:ℕ):ℝ)
    have hprev : m₀-3*(n:ℝ) = m+3 := by dsimp [m];push_cast;ring
    have hp : 0 < m := by dsimp [m]; linarith
    have hm3 : 3 ≤ m := hm
    have hh : 1/m^2 ≤ (2/3)*(1/m-1/(m+3)) := by
      have hm1 : 0 < m+3 := by linarith
      have he : (2/3)*(1/m-1/(m+3)) = 2/(m*(m+3)) := by
        field_simp [hp.ne',hm1.ne']
        ring
      rw [he]
      apply (div_le_div_iff₀ (sq_pos_of_pos hp) (mul_pos hp hm1)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hm3 hp.le]
    have ha : 3 ≤ m₀-3*(n:ℝ) := by rw [hprev]; linarith
    have hih := ih ha
    rw [hprev] at hih
    rw [Finset.sum_range_succ]
    change _ + 1/m^2 ≤ (2/3)*(1/m-1/m₀)
    linarith


/-- Iterate a one-step upper potential for the exact finite chronological
    kernel, freezing at a caller-provided first failure. -/
theorem trackingExpect_super_bound (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState → Prop) (f : TrackingState → ℝ)
    (h : ∀ s, ¬stop s → (ordinaryChoices T s.graph F).Nonempty →
      (∑ u ∈ ordinaryChoices T s.graph F, f (trackingNext T F s u)) /
        (ordinaryChoices T s.graph F).card ≤ f s)
    (n : ℕ) (s : TrackingState) :
    trackingExpect T F stop f n s ≤ f s := by
  classical
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    by_cases hh : stop s ∨ ¬(ordinaryChoices T s.graph F).Nonempty
    · rw [trackingExpect_stop T F stop _ _ _ hh]
    · push Not at hh
      rw [trackingExpect_go T F stop _ _ _ hh.1 hh.2]
      exact (div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => ih _)
        (Nat.cast_nonneg _)).trans (h s hh.1 hh.2)

/-- First-exit concentration with a deterministic, index-dependent log-MGF
    budget. The proof works on the shared genuine graph kernel; it can be
    applied to all vertex subsets and then combined using trackingHit_union. -/
theorem trackingHit_score_budget (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState → Prop) (score : TrackingState → ℝ)
    (q : ℕ → ℝ) (hQ : ∀ i, 0 ≤ q i) (θ a : ℝ) (hθ : 0 ≤ θ)
    (n : ℕ) (s : TrackingState) (h0 : s.index = 0)
    (hstep : ∀ z, ¬stop z → z.index < n → score z < a →
      (ordinaryChoices T z.graph F).Nonempty →
      (∑ u ∈ ordinaryChoices T z.graph F, Real.exp (θ*(score (trackingNext T F z u)-score z))) /
        ((ordinaryChoices T z.graph F).card:ℝ) ≤ Real.exp (q z.index)) :
    trackingHit T F (fun z => stop z ∨ n ≤ z.index)
      (fun z => z.index ≤ n ∧ a ≤ score z) n s ≤
      Real.exp (-θ*(a-score s)+(∑ i ∈ Finset.range n, q i)) := by
  classical
  let P (z : TrackingState) := z.index ≤ n ∧ a ≤ score z
  let S (z : TrackingState) := (stop z ∨ n ≤ z.index) ∨ P z
  let B (i : ℕ) := ∑ j ∈ Finset.range i, q j
  let f (z : TrackingState) := Real.exp (θ*score z-B z.index)
  let c := Real.exp (-θ*a+B n)
  have h (z : TrackingState) (hz : ¬S z) (ha : (ordinaryChoices T z.graph F).Nonempty) :
      (∑ u ∈ ordinaryChoices T z.graph F, f (trackingNext T F z u)) /
        (ordinaryChoices T z.graph F).card ≤ f z := by
    have hn : z.index < n := lt_of_not_ge fun hj => hz (Or.inl (Or.inr hj))
    have hA : score z < a := lt_of_not_ge fun h => hz (Or.inr ⟨hn.le,h⟩)
    have hmul := hstep z (fun h => hz (Or.inl (Or.inl h))) hn hA ha
    have hh (u : Offer) : f (trackingNext T F z u) =
        (f z*Real.exp (-q z.index))*Real.exp (θ*(score (trackingNext T F z u)-score z)) := by
      unfold f
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have he : (trackingNext T F z u).index = z.index+1 := rfl
      rw [he]
      dsimp only [B]
      rw [Finset.sum_range_succ]
      ring
    simp only [hh]
    rw [← Finset.mul_sum,mul_div_assoc]
    calc
      _ ≤ (f z*Real.exp (-q z.index))*Real.exp (q z.index) :=
        mul_le_mul_of_nonneg_left hmul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      _ = _ := by rw [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  have hp (z : TrackingState) : trackingBit P z ≤ c*f z := by
    by_cases hz : P z
    · simp only [trackingBit,hz,ite_true,c,f,← Real.exp_add,← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hbudget : B z.index ≤ B n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hz.1) fun i _ _ => hQ i
      have hscore := mul_le_mul_of_nonneg_left hz.2 hθ
      linarith
    · exact (show trackingBit P z = 0 by simp [trackingBit,hz]) ▸
        mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  change trackingExpect T F S (trackingBit P) n s ≤ _
  have hh := trackingExpect_mono T F S _ _ hp n s
  rw [trackingExpect_scale] at hh
  apply hh.trans
  have hpot := trackingExpect_super_bound T F S f h n s
  calc
    _ ≤ c*f s := mul_le_mul_of_nonneg_left hpot (Real.exp_nonneg _)
    _ = _ := by
      dsimp [c,f,B]
      rw [h0,Finset.range_zero,Finset.sum_empty,sub_zero,← Real.exp_add]
      congr 1
      ring


private theorem ordinaryEmpty_eq_live (T : Finset Offer) (g : Graph) :
    ordinaryChoices T g ∅ = liveProposals T g := by
  ext t
  simp [ordinaryChoices,liveProposals,touches]

set_option maxHeartbeats 1000000 in
/-- Proof-sized fixed-set tail step on the actual unprotected chain.
    The stopped score is e_G(X)/p_i and the argument only asks the
    common codegree guard before exit. -/
theorem inducedTracking_hit_bound (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState → Prop) (m₀ δ θ a : ℝ) (n : ℕ) (s : TrackingState)
    (hm₀ : 0 < m₀) (hm : 3 ≤ m₀-3*(n:ℝ)) (h0 : s.index=0)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hθ : 0 ≤ θ) (ha : 0 ≤ a)
    (hsmall : 3*θ ≤ (m₀-3*(n:ℝ))/m₀)
    (hgood : ∀ z, ¬stop z → z.index < n → z.graph.Nodup ∧
      (z.graph.toFinset.card:ℝ)=m₀-3*(z.index:ℝ) ∧
      ∃ D > 0, ∀ e ∈ z.graph, (1-δ)*D ≤ ((trackingWedges T z.graph e).card:ℝ) ∧
        ((trackingWedges T z.graph e).card:ℝ) ≤ (1+δ)*D) :
    let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀;
    let score (z : TrackingState) := (inducedTrackCount F z.graph:ℝ)/p z.index;
    trackingHit T ∅ (fun z => stop z ∨ n ≤ z.index)
      (fun z => z.index ≤ n ∧ a ≤ score z) n s ≤
      Real.exp (-θ*(a-score s)+
        ∑ i ∈ Finset.range n, (12*θ*δ*a/(m₀*p (i+1))+
          27*θ^2*a/(m₀*(p (i+1))^2))) := by
  let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀
  let score (z : TrackingState) := (inducedTrackCount F z.graph:ℝ)/p z.index
  let q (i : ℕ) := if i<n then 12*θ*δ*a/(m₀*p (i+1))+
          27*θ^2*a/(m₀*(p (i+1))^2) else 0
  have hpos (i : ℕ) (hi : i ≤ n) : 0 < p i := by
    have hh : (i:ℝ) ≤ (n:ℝ) := by exact_mod_cast hi
    exact div_pos (by linarith) hm₀
  have hq : ∀ i, 0 ≤ q i := by
    intro i
    by_cases hi : i<n
    · have hp := hpos (i+1) hi
      simp only [q,hi,ite_true]
      positivity
    · simp [q,hi]
  have hqsum : (∑ i ∈ Finset.range n, q i) =
      ∑ i ∈ Finset.range n, (12*θ*δ*a/(m₀*p (i+1))+
        27*θ^2*a/(m₀*(p (i+1))^2)) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [q,Finset.mem_range.mp hi]
  have ht := trackingHit_score_budget T ∅ stop score q hq θ a hθ n s h0 ?_
  · rw [hqsum] at ht
    exact ht
  intro z hz hi hscore hA
  let m := (z.graph.toFinset.card:ℝ)
  let Y := (inducedTrackCount F z.graph:ℝ)
  let d := inducedTrackDrift T F z.graph
  let p' := p (z.index+1)
  have hp' : 0 < p' := hpos _ hi
  rw [ordinaryEmpty_eq_live] at hA ⊢
  obtain ⟨hnd,hme,D,hD,htrack⟩ := hgood z hz hi
  have hmp : 3 < m := by
    have hh : ((z.index+1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast hi
    push_cast at hh
    change 3 < (z.graph.toFinset.card:ℝ)
    rw [hme]
    linarith
  have hpp : p' = (m-3)/m₀ := by
    dsimp [p',p,m]
    rw [hme]
    push_cast
    ring
  have hpcur : p z.index = m/m₀ := by simp [p,m,hme]
  have hge : (m₀-3*(n:ℝ))/m₀ ≤ p' := by
    apply div_le_div_of_nonneg_right _ hm₀.le
    have hh : ((z.index+1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast hi
    linarith
  have hscaled : |-θ/p'| ≤ 1/3 := by
    rw [abs_div,abs_of_pos hp',abs_neg,abs_of_nonneg hθ]
    apply (div_le_iff₀ hp').mpr
    linarith
  have hd := inducedTrackDrift_relative T F z.graph (by
    apply Finset.card_pos.mp
    have hn : (0:ℝ) < (z.graph.toFinset.card:ℝ) := by change (0:ℝ) < m; linarith
    exact_mod_cast hn) hA D δ hD hδ hδ' htrack
  change |d-3*Y/m| ≤ 12*δ*Y/m at hd
  have hnY : Y/m ≤ a/m₀ := by
    change Y/(p z.index) < a at hscore
    rw [hpcur, div_div_eq_mul_div] at hscore
    have hs := div_le_div_of_nonneg_right hscore.le hm₀.le
    have he : (Y*m₀/m)/m₀ = Y/m := by field_simp [hm₀.ne']
    simpa only [he] using hs
  have hmean : (3*Y/m-d)/p' ≤ 12*δ*a/(m₀*p') := by
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ hp'.le
    have hh := mul_le_mul_of_nonneg_left hnY (show 0 ≤ 12*δ by positivity)
    have h1 := (abs_le.mp hd).1
    have e3 : 3*Y/m = 3*(Y/m) := by ring
    have e12 : 12*δ*Y/m = 12*δ*(Y/m) := by ring
    have ea : 12*δ*a/m₀ = 12*δ*(a/m₀) := by ring
    rw [e3,e12] at h1
    rw [e3,ea]
    linarith
  have hd0 : 0 ≤ d := by
    unfold d inducedTrackDrift
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hdl : d ≤ 9*a/m₀ := by
    have hY : 0 ≤ Y := Nat.cast_nonneg _
    have hh := mul_le_mul_of_nonneg_right hδ' (show 0 ≤ Y/m by positivity)
    have h1 := (abs_le.mp hd).2
    have e3 : 3*Y/m = 3*(Y/m) := by ring
    have e12 : 12*δ*Y/m = 12*δ*(Y/m) := by ring
    rw [e3,e12] at h1
    rw [mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hnY (show (0:ℝ)≤9 by norm_num)]
  have hmgf := induced_normalized_centered_mgf T F z.graph hA p' θ
  have hstep (t : Offer) (hu : t ∈ liveProposals T z.graph) :
      θ*(score (trackingNext T ∅ z t)-score z) =
        θ*((3*Y/m-d)/p') + θ*((d-(inducedTrackLoss F t:ℝ))/p') := by
    change θ*((inducedTrackCount F (removeOffer z.graph t):ℝ)/p' - Y/p z.index) = _
    rw [hpcur,hpp, inducedTrack_normalized_step F z.graph hnd t
      (Finset.mem_filter.mp hu).2 m₀ hmp]
    ring
  have hfact :
      (∑ u ∈ liveProposals T z.graph, Real.exp (θ*(score (trackingNext T ∅ z u)-score z))) /
        ((liveProposals T z.graph).card:ℝ) =
      Real.exp (θ*((3*Y/m-d)/p')) *
        ((∑ t ∈ liveProposals T z.graph, Real.exp (θ*((d-(inducedTrackLoss F t:ℝ))/p'))) /
          ((liveProposals T z.graph).card:ℝ)) := by
    rw [← mul_div_assoc,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun u hu => by rw [hstep u hu,Real.exp_add]
  rw [hfact]
  apply (mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [q,hi,ite_true]
  have hψ := trackedPsi_le_square (-θ/p') hscaled
  have hs1 := mul_le_mul_of_nonneg_left hmean hθ
  have hs2 := (mul_le_mul_of_nonneg_right hψ hd0).trans
    (mul_le_mul_of_nonneg_left hdl (show 0 ≤ 3*(-θ/p')^2 by positivity))
  have he₁ : θ*(12*δ*a/(m₀*p'))=12*θ*δ*a/(m₀*p') := by ring
  have he₂ : 3*(-θ/p')^2*(9*a/m₀)=27*θ^2*a/(m₀*p'^2) := by ring
  rw [he₁] at hs1
  rw [he₂] at hs2
  exact add_le_add hs1 hs2

end JSP960.RemovalTerminalLaw
