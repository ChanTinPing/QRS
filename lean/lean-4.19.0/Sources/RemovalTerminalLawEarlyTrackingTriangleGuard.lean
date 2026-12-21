module

public import RemovalTerminalLawEarlyTrackingTriangleTail
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

/-- True deterministic quadratic drift error, needing only a live-edge
codegree corridor, not independent codegrees. -/
theorem actualTriangle_driftNumerator_of_codegrees (T : Finset Offer) (G : Graph)
    (hQ : (liveProposals T G).Nonempty) (hm : 3 < (G.toFinset.card:ℝ))
    (Y δ : ℝ) (hY : 0 < Y) (hδ' : δ ≤ 1/2)
    (hc : ∀ e ∈ G, |((trackingWedges T G e).card:ℝ)-Y| ≤ δ*Y) :
    |actualTriangleDriftNumerator T G| ≤ 2+6*δ^2*Y+18*Y/(G.toFinset.card:ℝ) := by
  let m := (G.toFinset.card:ℝ)
  let Q := ((liveProposals T G).card:ℝ)
  let V := actualTriangleCodegreeVariation T G
  have hm' : 0 < m := by linarith
  have hm0 : G.toFinset.Nonempty := Finset.card_pos.mp
    (by exact_mod_cast (show (0:ℝ) < (G.toFinset.card:ℝ) from hm'))
  have hq : 0 < Q := by
    change (0:ℝ) < ((liveProposals T G).card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hQ
  have hV := actualTriangleCodegreeVariation_le T G hm0 Y (δ*Y)
    (fun e he => hc e (List.mem_toFinset.mp he))
  have hsum := liveProposals_card_via_codegrees T G
  have hlow : (1/2)*m*Y ≤ 3*Q := by
    rw [←hsum]
    calc
      _ = ∑ _e ∈ G.toFinset, (1/2)*Y := by rw [Finset.sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro e he
        have hh := abs_le.mp (hc e (List.mem_toFinset.mp he))
        have hd := mul_le_mul_of_nonneg_right hδ' hY.le
        linarith only [hh.1,hd]
  have hhigh : 3*Q ≤ 2*m*Y := by
    rw [←hsum]
    calc
      _ ≤ ∑ _e ∈ G.toFinset, 2*Y := by
        apply Finset.sum_le_sum
        intro e he
        have hh := abs_le.mp (hc e (List.mem_toFinset.mp he))
        have hd := mul_le_mul_of_nonneg_right hδ' hY.le
        linarith only [hh.2,hd,hY]
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring
  have hratio : V/Q ≤ 6*δ^2*Y := by
    apply (div_le_iff₀ hq).mpr
    have hh : m*Y ≤ 6*Q := by linarith
    have h' := mul_le_mul_of_nonneg_left hh (show 0 ≤ δ^2*Y by positivity)
    have hVb : V ≤ m*(δ*Y)^2 := hV.2
    nlinarith only [h',hVb]
  have hcurve : (27/m^2-27/m^3)*Q ≤ 18*Y/m := by
    have he : (27/m^2)*Q ≤ 18*Y/m := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (sq_pos_of_pos hm')).mpr
      have hh := mul_le_mul_of_nonneg_left hhigh (show 0 ≤ (9:ℝ) by norm_num)
      have he : 18*Y/m*m^2=18*m*Y := by field_simp [hm'.ne']
      rw [he]
      linarith only [hh]
    rw [sub_mul]
    exact (sub_le_self _ (mul_nonneg (by positivity) hq.le)).trans he
  have hV0 : 0 ≤ V/Q := div_nonneg hV.1 hq.le
  have hcurve0 : 0 ≤ (27/m^2-27/m^3)*Q := by
    apply mul_nonneg _ hq.le
    rw [show 27/m^2-27/m^3=27*(m-1)/m^3 by field_simp [hm'.ne']]
    exact div_nonneg (mul_nonneg (by norm_num) (by linarith [hm])) (by positivity)
  change |2-V/Q-(27/m^2-27/m^3)*Q| ≤ 2+6*δ^2*Y+18*Y/m
  apply abs_le.mpr
  constructor <;> linarith only [hV0,hcurve0,hratio,hcurve]

/-- Combined deterministic per-phase normalized bias. -/
theorem actualTriangle_weighted_drift_of_codegrees (T : Finset Offer) (G : Graph)
    (hQ : (liveProposals T G).Nonempty) (m₀ N δ : ℝ)
    (hm₀ : 0 < m₀) (hm : 6 ≤ (G.toFinset.card:ℝ))
    (hN : 0 < N) (hδ' : δ ≤ 1/2)
    (hc : ∀ e ∈ G, |((trackingWedges T G e).card:ℝ)-N*((G.toFinset.card:ℝ)/m₀)^2| ≤
      δ*(N*((G.toFinset.card:ℝ)/m₀)^2)) :
    let m := (G.toFinset.card:ℝ);
    let p' := (m-3)/m₀;
    |actualTriangleDriftNumerator T G/p'^3| ≤
      2/p'^3+24*δ^2*N/p'+72*N/(m*p') := by
  let m := (G.toFinset.card:ℝ)
  let p := m/m₀
  let p' := (m-3)/m₀
  have hm' : 0 < m := by linarith
  have hp : 0 < p := div_pos hm' hm₀
  have hp' : 0 < p' := div_pos (by linarith) hm₀
  have h2 : p ≤ 2*p' := by
    have hh := div_le_div_of_nonneg_right (show m ≤ 2*(m-3) by linarith) hm₀.le
    simpa only [mul_div_assoc] using hh
  have hsq : p^2 ≤ 4*p'^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr h2) (add_nonneg (by positivity : 0 ≤ 2*p') hp.le)
    nlinarith only [hh]
  have hb := actualTriangle_driftNumerator_of_codegrees T G hQ (by linarith)
    (N*p^2) δ (by positivity) hδ' hc
  change |actualTriangleDriftNumerator T G/p'^3| ≤ 2/p'^3+24*δ^2*N/p'+72*N/(m*p')
  rw [abs_div, abs_of_pos (pow_pos hp' _)]
  apply (div_le_div_of_nonneg_right hb (show 0 ≤ p'^3 by positivity)).trans
  rw [add_div,add_div]
  have hB : 6*δ^2*(N*p^2)/p'^3 ≤ 24*δ^2*N/p' := by
    apply (div_le_iff₀ (pow_pos hp' _)).mpr
    have he : (24*δ^2*N/p')*p'^3=24*δ^2*N*p'^2 := by field_simp [hp'.ne']
    rw [he]
    have h := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 6*δ^2*N by positivity)
    linarith only [h]
  have hC : 18*(N*p^2)/m/p'^3 ≤ 72*N/(m*p') := by
    rw [div_div]
    apply (div_le_iff₀ (mul_pos hm' (pow_pos hp' _))).mpr
    have he : 72*N/(m*p')*(m*p'^3)=72*N*p'^2 := by
      field_simp [hm'.ne',hp'.ne']

    rw [he]
    have h := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 18*N by positivity)
    linarith only [h]
  exact add_le_add (add_le_add_right hB _) hC



theorem triangle_reciprocal_product_sum (m₀ : ℝ) (n : ℕ)
    (hm : 0 < m₀-3*(n:ℝ)) :
    (∑ i ∈ Finset.range n, 3/((m₀-3*(i:ℝ))*(m₀-3*((i+1:ℕ):ℝ)))) =
      1/(m₀-3*(n:ℝ))-1/m₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let m := m₀-3*(n:ℝ)
    let m' := m-3
    have hn : (m₀-3*((n+1:ℕ):ℝ)) = m' := by dsimp [m',m];push_cast;ring
    have hp' : 0 < m' := hn ▸ hm
    have hp : 0 < m := by dsimp [m'] at hp'; linarith
    have hh : 3/(m*m')=1/m'-1/m := by
      field_simp [hp.ne',hp'.ne']
      dsimp [m']
      ring
    rw [Finset.sum_range_succ,hn,ih hp]
    change (1/m-1/m₀)+3/(m*m')=1/m'-1/m₀
    rw [hh]
    ring

/-- Integrated triangle drift from the actual uniform live-codegree
corridor. The middle term is quadratic in its relative half-width. -/
theorem triangle_weighted_drift_budget (m₀ N δ : ℝ) (n : ℕ)
    (hm₀ : 0 < m₀) (hm : 3 ≤ m₀-3*(n:ℝ)) (hN : 0 < N) :
    let m (i : ℕ) := m₀-3*(i:ℝ);
    let p (i : ℕ) := m i/m₀;
    (∑ i ∈ Finset.range n, (2/(p (i+1))^3+24*δ^2*N/(p (i+1))+
      72*N/(m i*p (i+1)))) ≤
      (4/3)*m₀/(p n)^2+16*δ^2*N*m₀*(Real.log m₀-Real.log (m n))+24*N/(p n) := by
  let m (i : ℕ) := m₀-3*(i:ℝ)
  let p (i : ℕ) := m i/m₀
  have hmn : 0 < m n := by dsimp [m]; linarith
  have hs (i : ℕ) (hi : i∈Finset.range n) :
      2/(p (i+1))^3+24*δ^2*N/(p (i+1))+72*N/(m i*p (i+1)) ≤
      (4/3)*m₀^3*(3/(m i*(m (i+1))^2))+
      (24*δ^2*N*m₀)*(1/m (i+1))+(24*N*m₀)*(3/(m i*m (i+1))) := by
    have he (P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hPQ : P ≤ 2*Q) :
        2/(Q/m₀)^3+24*δ^2*N/(Q/m₀)+72*N/(P*(Q/m₀)) ≤
        (4/3)*m₀^3*(3/(P*Q^2))+(24*δ^2*N*m₀)*(1/Q)+(24*N*m₀)*(3/(P*Q)) := by
      have hfirst : 2/(Q/m₀)^3 ≤ (4/3)*m₀^3*(3/(P*Q^2)) := by
        have he' : 2/(Q/m₀)^3=(2*m₀^3)/(Q^3) := by rw [div_pow,div_div_eq_mul_div]
        rw [he']
        have hright : (4/3)*m₀^3*(3/(P*Q^2))=4*m₀^3/(P*Q^2) := by ring
        rw [hright]
        apply (div_le_div_iff₀ (pow_pos hQ _) (mul_pos hP (sq_pos_of_pos hQ))).mpr
        have h := mul_le_mul_of_nonneg_left hPQ (show 0 ≤ 2*m₀^3*Q^2 by positivity)
        linarith only [h]
      have hm2 : 24*δ^2*N/(Q/m₀)=(24*δ^2*N*m₀)*(1/Q) := by
        rw [div_div_eq_mul_div]; ring
      have hm3 : 72*N/(P*(Q/m₀))=(24*N*m₀)*(3/(P*Q)) := by
        field_simp [hm₀.ne',hP.ne',hQ.ne'] ; ring
      rw [hm2,hm3]
      exact add_le_add_left (add_le_add_left hfirst _) _
    have hip : ((i+1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have hm' : 3 ≤ m (i+1) := by dsimp [m];linarith
    have he' : m i=m (i+1)+3 := by dsimp [m];push_cast;ring
    exact he (m i) (m (i+1)) (by linarith) (by linarith) (by linarith)
  change (∑ i ∈ Finset.range n, (2/(p (i+1))^3+24*δ^2*N/(p (i+1))+
      72*N/(m i*p (i+1)))) ≤ _
  refine (Finset.sum_le_sum hs).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left (allPair_inverse_square_budget m₀ n hmn)
    (show 0 ≤ (4/3)*m₀^3 by positivity)
  have h2 := mul_le_mul_of_nonneg_left (induced_reciprocal_right_sum m₀ n hm)
    (show 0 ≤ 24*δ^2*N*m₀ by positivity)
  have h3 := congrArg (fun x : ℝ => (24*N*m₀)*x) (triangle_reciprocal_product_sum m₀ n hmn)
  change (24*N*m₀)*(∑ i ∈ Finset.range n, 3/(m i*m (i+1))) = _ at h3
  rw [h3]
  have hh1 : (4/3)*m₀^3*(1/(m n)^2-1/m₀^2) ≤ (4/3)*m₀/(p n)^2 := by
    have he : (4/3)*m₀/(p n)^2 = (4/3)*m₀^3*(1/(m n)^2) := by
      change _/(m n/m₀)^2 = _
      rw [div_pow,div_div_eq_mul_div]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
  have hh2 : (24*δ^2*N*m₀)*(2/3*(Real.log m₀-Real.log (m n))) =
      16*δ^2*N*m₀*(Real.log m₀-Real.log (m n)) := by ring
  have hh3 : (24*N*m₀)*(1/m n-1/m₀) ≤ 24*N/p n := by
    have he : 24*N/p n = (24*N*m₀)*(1/m n) := by
      change _/(m n/m₀) = _
      rw [div_div_eq_mul_div]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
  exact add_le_add (add_le_add (h1.trans hh1) (h2.trans_eq hh2)) hh3


set_option maxHeartbeats 750000 in
/-- Actual prefix concentration for Q/p³, with no separate triangle
regularity hypothesis. Only the real live codegree corridor is required
up to the common stopping time. -/
theorem actualTriangle_hit_from_codegree_guard (T : Finset Offer)
    (stop : TrackingState → Prop) (m₀ N δ θ a σ : ℝ)
    (n : ℕ) (s : TrackingState) (hm₀ : 0 < m₀) (hm : 3 ≤ m₀-3*(n:ℝ))
    (hN : 0 < N) (hδ : δ ≤ 1/2) (hθ : 0 ≤ θ) (hσ : |σ|=1) (h0 : s.index=0)
    (hsmall : 24*θ*N ≤ (m₀-3*(n:ℝ))/m₀)
    (hgood : ∀ z, ¬stop z → z.index < n →
      (liveProposals T z.graph).Nonempty → z.graph.Nodup ∧
      (z.graph.toFinset.card:ℝ)=m₀-3*(z.index:ℝ) ∧
      ∀ e ∈ z.graph, |((trackingWedges T z.graph e).card:ℝ)-N*((z.graph.toFinset.card:ℝ)/m₀)^2| ≤
        δ*(N*((z.graph.toFinset.card:ℝ)/m₀)^2)) :
    let m (i : ℕ) := m₀-3*(i:ℝ);
    let p (i : ℕ) := m i/m₀;
    let score (z : TrackingState) := σ*((liveProposals T z.graph).card:ℝ)/(p z.index)^3;
    trackingHit T ∅ (fun z => stop z ∨ n ≤ z.index)
      (fun z => z.index ≤ n ∧ a ≤ score z) n s ≤
      Real.exp (-θ*(a-score s) + θ*((4/3)*m₀/(p n)^2+
        16*δ^2*N*m₀*(Real.log m₀-Real.log (m n))+24*N/p n) +384*θ^2*N^2*m₀/p n) := by
  let m (i : ℕ) := m₀-3*(i:ℝ)
  let p (i : ℕ) := m i/m₀
  let b (i : ℕ) := 2/(p (i+1))^3+24*δ^2*N/(p (i+1))+72*N/(m i*p (i+1))
  let B (i : ℕ) := if i<n then b i else 0
  have hp (i : ℕ) (hi : i≤n) : 0 < m i := by
    have hi' : (i:ℝ) ≤ (n:ℝ) := by exact_mod_cast hi
    dsimp [m];linarith
  have hB (i : ℕ) : 0 ≤ B i := by
    by_cases hi : i<n
    · have hm0 := hp i hi.le
      have hm1 := hp (i+1) hi
      simp only [B,hi,ite_true,b,p]
      positivity
    · simp [B,hi]
  have hsum : (∑ i ∈ Finset.range n, B i) = ∑ i ∈ Finset.range n, b i := by
    exact Finset.sum_congr rfl fun i hi => by simp [B,Finset.mem_range.mp hi]
  have hs : 12*θ*(2*N) ≤ p n := by change _ ≤ p n at hsmall; linarith only [hsmall]
  have H := actualTriangle_normalized_hit T stop m₀ (2*N) θ a σ B n s
    hm₀ hm hB (by positivity) hθ hσ h0 hs ?_
  · apply H.trans
    apply Real.exp_le_exp.mpr
    rw [hsum]
    have h := mul_le_mul_of_nonneg_left (triangle_weighted_drift_budget m₀ N δ n hm₀ hm hN) hθ
    change θ*(∑ i ∈ Finset.range n, b i) ≤ θ*((4/3)*m₀/(p n)^2+
      16*δ^2*N*m₀*(Real.log m₀-Real.log (m n))+24*N/p n) at h
    have he : 96*θ^2*(2*N)^2*m₀/(p n) = 384*θ^2*N^2*m₀/(p n) := by ring
    change _ + θ*(∑ i ∈ Finset.range n, b i)+96*θ^2*(2*N)^2*m₀/(p n) ≤
      _ + θ*((4/3)*m₀/(p n)^2+16*δ^2*N*m₀*(Real.log m₀-Real.log (m n))+24*N/p n)+
          384*θ^2*N^2*m₀/(p n)
    rw [he]
    linarith only [h]
  intro z hz hi hA
  obtain ⟨hnd,hme,hC⟩ := hgood z hz hi hA
  refine ⟨hnd,hme,?_,?_⟩
  · intro e he
    have h := (abs_le.mp (hC e he)).2
    have h' := mul_le_mul_of_nonneg_right hδ
      (show 0 ≤ N*((z.graph.toFinset.card:ℝ)/m₀)^2 by positivity)
    nlinarith only [h,h',show 0 ≤ N*((z.graph.toFinset.card:ℝ)/m₀)^2 by positivity]
  · have hincr : m z.index=m (z.index+1)+3 := by dsimp [m];push_cast;ring
    have hmin : 3 ≤ m (z.index+1) := by
      have h := (show ((z.index+1:ℕ):ℝ) ≤ (n:ℝ) by exact_mod_cast hi)
      dsimp [m];linarith
    have h6 : 6 ≤ (z.graph.toFinset.card:ℝ) := by
      change (z.graph.toFinset.card:ℝ)=m z.index at hme
      rw [hme]
      linarith
    have hstep := actualTriangle_weighted_drift_of_codegrees T z.graph hA m₀ N δ
      hm₀ h6 hN hδ hC
    dsimp only at hstep
    change (z.graph.toFinset.card:ℝ)=m z.index at hme
    rw [hme,show (m z.index-3)/m₀=p (z.index+1) by rw [hincr]; dsimp [p]; ring]
    simpa only [B,hi,ite_true,b,←hme,←show (m z.index-3)/m₀=p (z.index+1) by rw [hincr]; dsimp [p]; ring] using hstep

end JSP960.RemovalTerminalLaw
