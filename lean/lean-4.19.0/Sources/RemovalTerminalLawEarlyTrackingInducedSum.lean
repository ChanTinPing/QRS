module

public import RemovalTerminalLawEarlyTrackingInduced
public import RemovalTerminalLawEarlyTrackingBootstrap
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess

theorem induced_reciprocal_right_sum (m₀ : ℝ) (n : ℕ)
    (hm : 3 ≤ m₀-3*(n:ℝ)) :
    (∑ i ∈ Finset.range n, 1/(m₀-3*((i+1:ℕ):ℝ))) ≤
      (2/3) * (Real.log m₀ - Real.log (m₀-3*(n:ℝ))) := by
  have h := tracking_reciprocal_edge_sum m₀ n (by linarith)
  have hs : (∑ i ∈ Finset.range n, 1/(m₀-3*((i+1:ℕ):ℝ))) ≤
      (2/3) * (∑ i ∈ Finset.range n, 3/(m₀-3*(i:ℝ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hn : ((i+1:ℕ):ℝ) ≤ (n:ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    push_cast at hn
    push_cast
    have h3 : 3 ≤ m₀-3*((i:ℝ)+1) := by linarith
    have hpos : 0 < m₀-3*((i:ℝ)+1) := by linarith
    have hprev : 0 < m₀-3*(i:ℝ) := by linarith
    have he : (2/3:ℝ) * (3/(m₀-3*(i:ℝ))) = 2/(m₀-3*(i:ℝ)) := by ring
    rw [he]
    apply (div_le_div_iff₀ hpos hprev).mpr
    linarith
  exact hs.trans (mul_le_mul_of_nonneg_left h (by norm_num))


/-- Budget at the final accepted-index density; no factor of the window length. -/
theorem inducedTracking_exp_budget (m₀ δ a : ℝ) (n : ℕ)
    (hm₀ : 0 < m₀) (hm : 3 ≤ m₀-3*(n:ℝ)) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hδlog : δ*(Real.log m₀ - Real.log (m₀-3*(n:ℝ))) ≤ 1/64) :
    let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀;
    let θ := p n/144;
    (∑ i ∈ Finset.range n, (12*θ*δ*a/(m₀*p (i+1))+
          27*θ^2*a/(m₀*(p (i+1))^2))) ≤ θ*a/4 := by
  let m (i : ℕ) := m₀-3*(i:ℝ)
  let p (i : ℕ) := m i/m₀
  let θ := p n/144
  have hmn : 0 < m n := by dsimp [m]; linarith
  have hθ : 0 ≤ θ := by dsimp [θ,p]; positivity
  change (∑ i ∈ Finset.range n, (12*θ*δ*a/(m₀*p (i+1))+
          27*θ^2*a/(m₀*(p (i+1))^2))) ≤ θ*a/4
  have hre : (∑ i ∈ Finset.range n, (12*θ*δ*a/(m₀*p (i+1))+
          27*θ^2*a/(m₀*(p (i+1))^2))) =
      (12*θ*δ*a)*(∑ i ∈ Finset.range n, 1/m (i+1)) +
      (27*θ^2*a*m₀)*(∑ i ∈ Finset.range n, 1/(m (i+1))^2) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hn : ((i+1:ℕ):ℝ) ≤ (n:ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have hp : 0 < m (i+1) := by dsimp [m]; linarith [hmn]
    dsimp [p]
    field_simp [hm₀.ne',hp.ne']

  rw [hre]
  have h1 := mul_le_mul_of_nonneg_left (induced_reciprocal_right_sum m₀ n hm)
    (show 0 ≤ 12*θ*δ*a by positivity)
  have h2 := mul_le_mul_of_nonneg_left (induced_reciprocal_square_sum m₀ n hm)
    (show 0 ≤ 27*θ^2*a*m₀ by positivity)
  change 12*θ*δ*a*(∑ i ∈ Finset.range n, 1/m (i+1)) ≤ _ at h1
  change 27*θ^2*a*m₀*(∑ i ∈ Finset.range n, 1/(m (i+1))^2) ≤ _ at h2
  have h1' := mul_le_mul_of_nonneg_left hδlog (show 0 ≤ 8*θ*a by positivity)
  have h2' : 27*θ^2*a*m₀*((2/3)*(1/m n-1/m₀)) ≤ θ*a/8 := by
    have he : 27*θ^2*a*m₀*((2/3)*(1/m n-1/m₀)) = θ*a/8-18*θ^2*a := by
      dsimp [θ,p]
      field_simp [hm₀.ne',hmn.ne']
      ring
    rw [he]
    linarith [show 0 ≤ 18*θ^2*a by positivity]
  change 27*θ^2*a*m₀*(∑ i ∈ Finset.range n, 1/(m (i+1))^2) ≤
    27*θ^2*a*m₀*((2/3)*(1/m n-1/m₀)) at h2
  nlinarith only [h1,h1',h2,h2']


/-- One actual induced set (or any prescribed edge set), at every time
before the common codegree stop. The final density sets the tail scale. -/
theorem inducedTracking_hit_exponential (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState → Prop) (m₀ δ a : ℝ) (n : ℕ) (s : TrackingState)
    (hm₀ : 0 < m₀) (hm : 3 ≤ m₀-3*(n:ℝ)) (h0 : s.index=0)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (ha : 0 ≤ a)
    (hδlog : δ*(Real.log m₀ - Real.log (m₀-3*(n:ℝ))) ≤ 1/64)
    (hinitial : (inducedTrackCount F s.graph:ℝ) ≤ a/2)
    (hgood : ∀ z, ¬stop z → z.index < n → z.graph.Nodup ∧
      (z.graph.toFinset.card:ℝ)=m₀-3*(z.index:ℝ) ∧
      ∃ D > 0, ∀ e ∈ z.graph, (1-δ)*D ≤ ((trackingWedges T z.graph e).card:ℝ) ∧
        ((trackingWedges T z.graph e).card:ℝ) ≤ (1+δ)*D) :
    let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀;
    trackingHit T ∅ (fun z => stop z ∨ n ≤ z.index)
      (fun z => z.index ≤ n ∧ a ≤ (inducedTrackCount F z.graph:ℝ)/p z.index)
      n s ≤ Real.exp (-a*p n/576) := by
  let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀
  let θ := p n/144
  have hpn : 0 < p n := div_pos (by linarith) hm₀
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hsmall : 3*θ ≤ p n := by dsimp [θ]; linarith
  have H := inducedTracking_hit_bound T F stop m₀ δ θ a n s
    hm₀ hm h0 hδ hδ' hθ ha hsmall hgood
  refine H.trans (Real.exp_le_exp.mpr ?_)
  have Hsum := inducedTracking_exp_budget m₀ δ a n hm₀ hm hδ ha hδlog
  change (∑ i ∈ Finset.range n, (12*θ*δ*a/(m₀*p (i+1))+
          27*θ^2*a/(m₀*(p (i+1))^2))) ≤ θ*a/4 at Hsum
  change -θ*(a-(inducedTrackCount F s.graph:ℝ)/p s.index)+
        (∑ i ∈ Finset.range n, (12*θ*δ*a/(m₀*p (i+1))+
          27*θ^2*a/(m₀*(p (i+1))^2))) ≤ -a*p n/576
  have hp0 : p s.index = 1 := by simp [p,h0,hm₀.ne']
  rw [hp0,div_one]
  have hin := mul_le_mul_of_nonneg_left hinitial hθ
  have he : -a*p n/576 = -θ*a/4 := by dsimp [θ]; ring
  rw [he]
  nlinarith only [Hsum,hin]

end JSP960.RemovalTerminalLaw
