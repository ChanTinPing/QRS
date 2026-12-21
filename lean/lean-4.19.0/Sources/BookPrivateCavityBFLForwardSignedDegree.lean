module

public import RemovalTerminalLawEarlyTrackingInducedSum
@[expose] public section
namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators

private theorem degreeOrdinaryEmpty_eq_live (T : Finset Offer) (g : Graph) :
    ordinaryChoices T g ∅ = liveProposals T g := by
  classical
  ext t
  simp [ordinaryChoices,liveProposals,touches]

set_option maxHeartbeats 1100000 in
theorem signed_inducedTracking_hit_bound (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState → Prop) (m₀ δ θ a σ A : ℝ) (n : ℕ) (s : TrackingState)
    (hm₀ : 0 < m₀) (hm : 3 ≤ m₀-3*(n:ℝ)) (h0 : s.index=0)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hθ : 0 ≤ θ) (hσ : |σ| = 1) (hA0 : 0 ≤ A)
    (hsmall : 3*θ ≤ (m₀-3*(n:ℝ))/m₀)
    (hgood : ∀ z, ¬stop z → z.index < n → z.graph.Nodup ∧
      (z.graph.toFinset.card:ℝ)=m₀-3*(z.index:ℝ) ∧
      ∃ D > 0, ∀ e ∈ z.graph, (1-δ)*D ≤ ((trackingWedges T z.graph e).card:ℝ) ∧
        ((trackingWedges T z.graph e).card:ℝ) ≤ (1+δ)*D)
    (hCap : ∀ z, ¬stop z → z.index < n → (inducedTrackCount F z.graph:ℝ) ≤
      A*((m₀-3*(z.index:ℝ))/m₀)) :
    let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀;
    let score (z : TrackingState) := σ*(inducedTrackCount F z.graph:ℝ)/p z.index;
    trackingHit T ∅ (fun z => stop z ∨ n ≤ z.index)
      (fun z => z.index ≤ n ∧ a ≤ score z) n s ≤
      Real.exp (-θ*(a-score s)+
        ∑ i ∈ Finset.range n, (12*θ*δ*A/(m₀*p (i+1))+
          27*θ^2*A/(m₀*(p (i+1))^2))) := by
  let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀
  let score (z : TrackingState) := σ*(inducedTrackCount F z.graph:ℝ)/p z.index
  let q (i : ℕ) := if i<n then 12*θ*δ*A/(m₀*p (i+1))+
          27*θ^2*A/(m₀*(p (i+1))^2) else 0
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
      ∑ i ∈ Finset.range n, (12*θ*δ*A/(m₀*p (i+1))+
        27*θ^2*A/(m₀*(p (i+1))^2)) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [q,Finset.mem_range.mp hi]
  have ht := trackingHit_score_budget T ∅ stop score q hq θ a hθ n s h0 ?_
  · rw [hqsum] at ht
    exact ht
  intro z hz hi _ hA
  let m := (z.graph.toFinset.card:ℝ)
  let Y := (inducedTrackCount F z.graph:ℝ)
  let d := inducedTrackDrift T F z.graph
  let p' := p (z.index+1)
  have hp' : 0 < p' := hpos _ hi
  rw [degreeOrdinaryEmpty_eq_live] at hA ⊢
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
  have hscaled : |-σ*θ/p'| ≤ 1/3 := by
    rw [abs_div,abs_of_pos hp',abs_mul,abs_neg,hσ,one_mul,abs_of_nonneg hθ]
    apply (div_le_iff₀ hp').mpr
    linarith
  have hd := inducedTrackDrift_relative T F z.graph (by
    apply Finset.card_pos.mp
    have hn : (0:ℝ) < (z.graph.toFinset.card:ℝ) := by change (0:ℝ) < m; linarith
    exact_mod_cast hn) hA D δ hD hδ hδ' htrack
  change |d-3*Y/m| ≤ 12*δ*Y/m at hd
  have hnY : Y/m ≤ A/m₀ := by
    have hh := hCap z hz hi
    change Y ≤ A*p z.index at hh
    rw [hpcur] at hh
    apply (div_le_div_iff₀ (by linarith : 0 < m) hm₀).mpr
    have h := mul_le_mul_of_nonneg_right hh hm₀.le
    have he : A*(m/m₀)*m₀=A*m := by field_simp [hm₀.ne']
    rwa [he] at h
  have hmean : σ*((3*Y/m-d)/p') ≤ 12*δ*A/(m₀*p') := by
    have h := le_abs_self (σ*((3*Y/m-d)/p'))
    rw [abs_mul,hσ,one_mul,abs_div,abs_of_pos hp',abs_sub_comm] at h
    apply h.trans
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ hp'.le
    exact hd.trans (by
      rw [mul_div_assoc,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hnY (by positivity))
  have hd0 : 0 ≤ d := by
    unfold d inducedTrackDrift
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hdl : d ≤ 9*A/m₀ := by
    have hY : 0 ≤ Y := Nat.cast_nonneg _
    have hh := mul_le_mul_of_nonneg_right hδ' (show 0 ≤ Y/m by positivity)
    have h1 := (abs_le.mp hd).2
    have e3 : 3*Y/m = 3*(Y/m) := by ring
    have e12 : 12*δ*Y/m = 12*δ*(Y/m) := by ring
    rw [e3,e12] at h1
    rw [mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hnY (show (0:ℝ)≤9 by norm_num)]
  have hmgf := induced_normalized_centered_mgf T F z.graph hA p' (σ*θ)
  have hstep (t : Offer) (hu : t ∈ liveProposals T z.graph) :
      θ*(score (trackingNext T ∅ z t)-score z) =
        θ*(σ*((3*Y/m-d)/p')) + (σ*θ)*((d-(inducedTrackLoss F t:ℝ))/p') := by
    change θ*(σ*(inducedTrackCount F (removeOffer z.graph t):ℝ)/p' - σ*Y/p z.index) = _
    rw [hpcur,hpp,show σ*(inducedTrackCount F (removeOffer z.graph t):ℝ)/((m-3)/m₀)-σ*Y/(m/m₀) =
        σ*((inducedTrackCount F (removeOffer z.graph t):ℝ)/((m-3)/m₀)-Y/(m/m₀)) by ring,
      inducedTrack_normalized_step F z.graph hnd t (Finset.mem_filter.mp hu).2 m₀ hmp]
    ring
  have hfact :
      (∑ u ∈ liveProposals T z.graph, Real.exp (θ*(score (trackingNext T ∅ z u)-score z))) /
        ((liveProposals T z.graph).card:ℝ) =
      Real.exp (θ*(σ*((3*Y/m-d)/p'))) *
        ((∑ t ∈ liveProposals T z.graph, Real.exp ((σ*θ)*((d-(inducedTrackLoss F t:ℝ))/p'))) /
          ((liveProposals T z.graph).card:ℝ)) := by
    rw [← mul_div_assoc,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun u hu => by rw [hstep u hu,Real.exp_add]
  rw [hfact]
  apply (mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [q,hi,ite_true]
  have hψ := trackedPsi_le_square (-σ*θ/p') hscaled
  have hs1 := mul_le_mul_of_nonneg_left hmean hθ
  have hs2 := (mul_le_mul_of_nonneg_right hψ hd0).trans
    (mul_le_mul_of_nonneg_left hdl (show 0 ≤ 3*(-σ*θ/p')^2 by positivity))
  have he₁ : θ*(12*δ*A/(m₀*p'))=12*θ*δ*A/(m₀*p') := by ring
  have he₂ : 3*(-σ*θ/p')^2*(9*A/m₀)=27*θ^2*A/(m₀*p'^2) := by
    have hσ2 : σ^2=1 := by rw [← sq_abs,hσ]; norm_num
    rw [div_pow,mul_pow,neg_sq,hσ2,one_mul]
    ring
  rw [he₁] at hs1
  rw [he₂] at hs2
  exact add_le_add hs1 (by simpa only [neg_mul] using hs2)

end JSP960.BookPrivateCavity

