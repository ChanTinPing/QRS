module

public import BookPrivateCavityBFLForwardDegreeAbs
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators

theorem inducedTracking_hit_abs_exponential (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState → Prop) (m₀ δ a A : ℝ) (n : ℕ) (s : TrackingState)
    (hm₀ : 0 < m₀) (hm : 3 ≤ m₀-3*(n:ℝ)) (h0 : s.index=0)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (ha : 0 ≤ a) (hA : 0 < A)
    (hInit : (inducedTrackCount F s.graph:ℝ)+a ≤ A)
    (hδlog : δ*(Real.log m₀ - Real.log (m₀-3*(n:ℝ))) ≤ a/(32*A))
    (hgood : ∀ z, ¬stop z → z.index < n → z.graph.Nodup ∧
      (z.graph.toFinset.card:ℝ)=m₀-3*(z.index:ℝ) ∧
      ∃ D > 0, ∀ e ∈ z.graph, (1-δ)*D ≤ ((trackingWedges T z.graph e).card:ℝ) ∧
        ((trackingWedges T z.graph e).card:ℝ) ≤ (1+δ)*D) :
    let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀;
    trackingHit T ∅ (fun z => stop z ∨ n ≤ z.index)
      (fun z => z.index ≤ n ∧ a ≤
        |(inducedTrackCount F z.graph:ℝ)/p z.index-(inducedTrackCount F s.graph:ℝ)|) n s ≤
      2*Real.exp (-(p n)*a^2/(144*A)) := by
  let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀
  let θ := p n*a/(72*A)
  have hpn : 0 < p n := div_pos (by linarith) hm₀
  have hθ : 0 ≤ θ := by positivity
  have haA : a ≤ A := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hInit
  have hsmall : 3*θ ≤ p n := by
    dsimp [θ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 72*A by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left haA hpn.le]
  have H := inducedTracking_hit_abs T F stop m₀ δ θ a n s
    hm₀ hm h0 hδ hδ' hθ ha hsmall hgood
  refine H.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hB := signed_inducedTracking_exp_budget m₀ δ a A n hm₀ hm hδ ha hA hδlog
  have hterm (i : ℕ) (hi : i<n) :
    12*θ*δ*((inducedTrackCount F s.graph:ℝ)+a)/(m₀*p (i+1))+
      27*θ^2*((inducedTrackCount F s.graph:ℝ)+a)/(m₀*(p (i+1))^2) ≤
    12*θ*δ*A/(m₀*p (i+1))+27*θ^2*A/(m₀*(p (i+1))^2) := by
    have hI : ((i+1:ℕ):ℝ) ≤ n := by exact_mod_cast hi
    have hp : 0 < p (i+1) := div_pos (by linarith) hm₀
    exact add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hInit (by positivity)) (by positivity))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hInit (by positivity)) (by positivity))
  have hS : (∑ i ∈ Finset.range n,
      (12*θ*δ*((inducedTrackCount F s.graph:ℝ)+a)/(m₀*p (i+1))+
        27*θ^2*((inducedTrackCount F s.graph:ℝ)+a)/(m₀*(p (i+1))^2))) ≤ θ*a/2 := by
    exact (Finset.sum_le_sum fun i hi => hterm i (Finset.mem_range.mp hi)).trans hB
  have he : -(p n)*a^2/(144*A) = -θ*a/2 := by dsimp [θ]; ring
  rw [he]
  linarith only [hS]

end JSP960.BookPrivateCavity

