module

public import BookPrivateCavityBFLForwardSignedDegree
@[expose] public section
namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators
theorem signed_inducedTracking_exp_budget (m₀ δ a A : ℝ) (n : ℕ)
    (hm₀ : 0 < m₀) (hm : 3 ≤ m₀-3*(n:ℝ)) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hA : 0 < A)
    (hδlog : δ*(Real.log m₀ - Real.log (m₀-3*(n:ℝ))) ≤ a/(32*A)) :
    let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀;
    let θ := p n*a/(72*A);
    (∑ i ∈ Finset.range n, (12*θ*δ*A/(m₀*p (i+1))+
          27*θ^2*A/(m₀*(p (i+1))^2))) ≤ θ*a/2 := by
  let m (i : ℕ) := m₀-3*(i:ℝ)
  let p (i : ℕ) := m i/m₀
  let θ := p n*a/(72*A)
  have hmn : 0 < m n := by dsimp [m]; linarith
  have hθ : 0 ≤ θ := by dsimp [θ,p]; positivity
  change (∑ i ∈ Finset.range n, (12*θ*δ*A/(m₀*p (i+1))+
          27*θ^2*A/(m₀*(p (i+1))^2))) ≤ θ*a/2
  have hre : (∑ i ∈ Finset.range n, (12*θ*δ*A/(m₀*p (i+1))+
          27*θ^2*A/(m₀*(p (i+1))^2))) =
      (12*θ*δ*A)*(∑ i ∈ Finset.range n, 1/m (i+1)) +
      (27*θ^2*A*m₀)*(∑ i ∈ Finset.range n, 1/(m (i+1))^2) := by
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
    (show 0 ≤ 12*θ*δ*A by positivity)
  have h2 := mul_le_mul_of_nonneg_left (induced_reciprocal_square_sum m₀ n hm)
    (show 0 ≤ 27*θ^2*A*m₀ by positivity)
  change 12*θ*δ*A*(∑ i ∈ Finset.range n, 1/m (i+1)) ≤ _ at h1
  change 27*θ^2*A*m₀*(∑ i ∈ Finset.range n, 1/(m (i+1))^2) ≤ _ at h2
  have h1' := mul_le_mul_of_nonneg_left hδlog (show 0 ≤ 8*θ*A by positivity)
  have h2' : 27*θ^2*A*m₀*((2/3)*(1/m n-1/m₀)) ≤ θ*a/4 := by
    have he : 27*θ^2*A*m₀*((2/3)*(1/m n-1/m₀)) = θ*a/4-18*θ^2*A := by
      dsimp [θ,p]
      field_simp [hm₀.ne',hmn.ne',hA.ne']
      ring
    rw [he]
    linarith [show 0 ≤ 18*θ^2*A by positivity]
  change 27*θ^2*A*m₀*(∑ i ∈ Finset.range n, 1/(m (i+1))^2) ≤
    27*θ^2*A*m₀*((2/3)*(1/m n-1/m₀)) at h2
  have h1'' : 8*θ*A*(a/(32*A)) = θ*a/4 := by
    field_simp [hA.ne'] ; ring
  rw [h1''] at h1'
  nlinarith only [h1,h1',h2,h2']


private theorem trackingHit_stop_redundant
    (T : Finset Offer) (F : Finset Edge) (S P Q : TrackingState → Prop)
    (hPQ : ∀ z, P z → Q z) (n : ℕ) (s : TrackingState) :
    trackingHit T F S Q n s = trackingHit T F (fun z => S z ∨ P z) Q n s := by
  unfold trackingHit
  congr 1
  funext z
  apply propext
  constructor
  · exact fun h => h.elim (fun h => Or.inl (Or.inl h)) Or.inr
  · exact fun h => h.elim (fun h => h.elim Or.inl (fun h => Or.inr (hPQ z h))) Or.inr

set_option maxHeartbeats 1000000 in
/-- Exact two-sided normalized loss concentration, against the first
actual crossing with no additional externally imposed degree guard. -/
theorem inducedTracking_hit_abs (T : Finset Offer) (F : Finset Edge)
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
    let A := (inducedTrackCount F s.graph:ℝ)+a;
    trackingHit T ∅ (fun z => stop z ∨ n ≤ z.index)
      (fun z => z.index ≤ n ∧ a ≤ |score z-(inducedTrackCount F s.graph:ℝ)|) n s ≤
      2*Real.exp (-θ*a+
        ∑ i ∈ Finset.range n, (12*θ*δ*A/(m₀*p (i+1))+
          27*θ^2*A/(m₀*(p (i+1))^2))) := by
  let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀
  let Y₀ : ℝ := inducedTrackCount F s.graph
  let A := Y₀+a
  let score (z : TrackingState) := (inducedTrackCount F z.graph:ℝ)/p z.index
  let P (z : TrackingState) := z.index ≤ n ∧ A ≤ score z
  let M (z : TrackingState) := z.index ≤ n ∧ a-Y₀ ≤ -score z
  let S (z : TrackingState) := stop z ∨ n ≤ z.index
  let S' (z : TrackingState) := stop z ∨ P z
  have hStop (z : TrackingState) : (S z ∨ P z) = (S' z ∨ n ≤ z.index) := by
    apply propext
    simp only [S,S']; tauto
  have hCap (z : TrackingState) (hz : ¬S' z) (hi : z.index < n) :
      (inducedTrackCount F z.graph:ℝ) ≤ A*p z.index := by
    have hp : 0 < p z.index := by
      have hh : (z.index:ℝ) ≤ n := by exact_mod_cast hi.le
      exact div_pos (by linarith) hm₀
    apply (div_le_iff₀ hp).mp
    change score z ≤ A
    exact le_of_lt (lt_of_not_ge (fun h => hz (Or.inr ⟨hi.le,h⟩)))
  have hg (z : TrackingState) (hz : ¬S' z) (hi : z.index<n) :=
    hgood z (fun h => hz (Or.inl h)) hi
  have hA : 0 ≤ A := by unfold A Y₀; positivity
  have hp0 : p s.index=1 := by simp [p,h0,hm₀.ne']
  let R := Real.exp (-θ*a+∑ i ∈ Finset.range n,
    (12*θ*δ*A/(m₀*p (i+1))+27*θ^2*A/(m₀*(p (i+1))^2)))
  have hP := signed_inducedTracking_hit_bound T F S' m₀ δ θ A 1 A n s
    hm₀ hm h0 hδ hδ' hθ (by norm_num) hA hsmall hg hCap
  have hM := signed_inducedTracking_hit_bound T F S' m₀ δ θ (a-Y₀) (-1) A n s
    hm₀ hm h0 hδ hδ' hθ (by norm_num) hA hsmall hg hCap
  dsimp only at hP hM
  simp only [one_mul] at hP
  have hP' : trackingHit T ∅ (fun z => S' z ∨ n ≤ z.index) P n s ≤ R := by
    convert hP using 2
    change -θ*a+_ = -θ*(A-Y₀/p s.index)+_
    rw [hp0,div_one]
    dsimp [A]
    ring
  have hM' : trackingHit T ∅ (fun z => S' z ∨ n ≤ z.index) M n s ≤ R := by
    simp only [neg_one_mul,neg_div] at hM
    convert hM using 2
    change -θ*a+_ = -θ*(a-Y₀- -(Y₀/p s.index))+_
    rw [hp0,div_one]
    ring
  have hPM : (fun z => z.index ≤ n ∧ a ≤ |score z-Y₀|) = fun z => P z ∨ M z := by
    funext z
    apply propext
    rw [le_abs]
    simp only [P,M]
    constructor
    · rintro ⟨hn,h | h⟩
      · exact Or.inl ⟨hn,by dsimp [A]; linarith⟩
      · exact Or.inr ⟨hn,by linarith⟩
    · rintro (⟨hn,h⟩ | ⟨hn,h⟩)
      · exact ⟨hn,Or.inl (by dsimp [A] at h; linarith)⟩
      · exact ⟨hn,Or.inr (by linarith)⟩
  change trackingHit T ∅ S _ n s ≤ 2*R
  rw [hPM, trackingHit_stop_redundant T ∅ S P (fun z => P z ∨ M z) (fun _ => Or.inl) n s]
  simp_rw [hStop]
  have hU := trackingHit_or T ∅ (fun z => S' z ∨ n ≤ z.index) P M n s
  exact hU.trans (by linarith only [hP',hM'])


end JSP960.BookPrivateCavity

