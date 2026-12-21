module

public import BookPrivateCavityBFLForwardSideHarmonic
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators

private theorem trackingHit_redundant_stop
    (T : Finset Offer) (E : Finset Edge) (stop P Q : TrackingState→Prop)
    (hPQ : ∀ z,P z→Q z) (n : ℕ) (s : TrackingState) :
    trackingHit T E stop Q n s = trackingHit T E (fun z => stop z∨P z) Q n s := by
  unfold trackingHit
  congr 1
  funext z
  apply propext
  constructor
  · exact fun h => h.elim (fun h => Or.inl (Or.inl h)) Or.inr
  · exact fun h => h.elim (fun h => h.elim Or.inl (fun h => Or.inr (hPQ z h))) Or.inr

set_option maxHeartbeats 1800000 in
/-- Whole-window actual side-core concentration. The size cap follows
from stopping on the upper deviation; it is not an independent premise. -/
theorem side_actual_normalized_abs_tail {j N : ℕ}
    (F : ForwardSideFan j) (root : ℕ→Fin N) (A : Finset (Fin (j+1)→Fin N))
    (hA : A⊆sideCoreRoster F root)
    (T : Finset Offer) (stop : TrackingState→Prop)
    (n : ℕ) (s : TrackingState) (m₀ κ eps xi Dmin θ a a₀ : ℝ) (scale : ℕ→ℝ)
    (h0 : s.index=0) (hθ : 0≤θ) (ha : a≤1)
    (hInit : |rootedExtCount A (sideImageTests F root) s.graph/scale s.index-1|≤a₀)
    (hm : 3<m₀-3*(n:ℝ)) (hmLarge : 6*(F.edges.card:ℝ)≤m₀-3*(n:ℝ))
    (hκ : 0<κ) (hD : 0<Dmin) (hDmin : Dmin≤κ*(m₀-3*(n:ℝ))^2)
    (hE : 0≤eps) (hE1 : eps≤1/2) (hXi : 0≤xi)
    (hS : ∀ i,0<scale i) (hSmin : ∀ i≤n,1≤xi*scale i)
    (hScale : ∀ i<n,
      scale (i+1)=scale i*(1-3/(m₀-3*(i:ℝ)))^F.edges.card)
    (hθsmall : θ*(3*((j+1:ℕ):ℝ)+1)*xi≤1/2)
    (hg : ∀ z,¬stop z → z.index<n →
      (ordinaryChoices T z.graph ∅).Nonempty →
      z.graph.Nodup ∧ (z.graph.toFinset.card:ℝ)=m₀-3*(z.index:ℝ) ∧
      (∀ e∈z.graph,
        (1-eps)*(κ*(m₀-3*(z.index:ℝ))^2)≤((trackingWedges T z.graph e).card:ℝ) ∧
        ((trackingWedges T z.graph e).card:ℝ)≤(1+eps)*(κ*(m₀-3*(z.index:ℝ))^2)) ∧
      (∀ (pin : Fin (j+1)) (tip : Fin N),
        rootedExtCount (sidePinnedRoster F root pin tip) (sideImageTests F root) z.graph≤
          xi*scale z.index)) :
    let mMin := m₀-3*(n:ℝ);
    let q := F.edges.card;
    let B₀ := 48*(q:ℝ)*eps+24*(q:ℝ)^2/Dmin+36*(q:ℝ)^2/mMin;
    let V₀ := 72*(q:ℝ)*(3*((j+1:ℕ):ℝ)+1)*xi;
    let score (z : TrackingState) := rootedExtCount A (sideImageTests F root) z.graph/scale z.index;
    trackingHit T ∅ (fun z => stop z ∨ n≤z.index)
      (fun z => z.index≤n ∧ a≤|score z-1|) n s ≤
      2*Real.exp (-θ*(a-a₀)+(θ*B₀+θ^2*V₀)*(Real.log m₀-Real.log mMin)/3) := by
  let mMin := m₀-3*(n:ℝ)
  let q := F.edges.card
  let B₀ := 48*(q:ℝ)*eps+24*(q:ℝ)^2/Dmin+36*(q:ℝ)^2/mMin
  let V₀ := 72*(q:ℝ)*(3*((j+1:ℕ):ℝ)+1)*xi
  let score (z : TrackingState) := rootedExtCount A (sideImageTests F root) z.graph/scale z.index
  let P (z : TrackingState) := z.index≤n ∧ 1+a≤score z
  let Q (z : TrackingState) := z.index≤n ∧ a-1≤ -score z
  let stop' (z : TrackingState) := stop z∨P z
  let C := Real.exp (-θ*(a-a₀)+(θ*B₀+θ^2*V₀)*(Real.log m₀-Real.log mMin)/3)
  have hCap (z : TrackingState) (hZ : score z < 1+a) :
      rootedExtCount A (sideImageTests F root) z.graph≤2*scale z.index := by
    have h := (div_le_iff₀ (hS z.index)).mp hZ.le
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [ha]) (hS _).le)
  have hGood (z : TrackingState) (hz : ¬stop' z) (hi : z.index<n)
      (hO : (ordinaryChoices T z.graph ∅).Nonempty) :=
    hg z (fun h => hz (Or.inl h)) hi hO
  have hP := side_actual_normalized_harmonic_tail F root A hA T stop' n s m₀ κ eps xi Dmin θ
    1 (1+a) scale h0 hθ (by norm_num) hm hmLarge hκ hD hDmin hE hE1 hXi hS hSmin hScale hθsmall
    (by
      intro z hz hi hTest hO
      obtain ⟨hnd,hM,hr,hpin⟩ := hGood z hz hi hO
      exact ⟨hnd,hM,hCap _ (by simpa only [one_mul] using hTest),hr,hpin⟩)
  have hQ := side_actual_normalized_harmonic_tail F root A hA T stop' n s m₀ κ eps xi Dmin θ
    (-1) (a-1) scale h0 hθ (by norm_num) hm hmLarge hκ hD hDmin hE hE1 hXi hS hSmin hScale hθsmall
    (by
      intro z hz hi _ hO
      obtain ⟨hnd,hM,hr,hpin⟩ := hGood z hz hi hO
      have hTest : score z<1+a := lt_of_not_ge (fun h => hz (Or.inr ⟨hi.le,h⟩))
      exact ⟨hnd,hM,hCap _ hTest,hr,hpin⟩)
  have hP' : trackingHit T ∅ (fun z => stop' z∨n≤z.index) P n s≤C := by
    dsimp only at hP
    simp only [one_mul] at hP
    refine hP.trans (Real.exp_le_exp.mpr ?_)
    change -θ*(1+a-score s)+(θ*B₀+θ^2*V₀)*(Real.log m₀-Real.log mMin)/3 ≤
      -θ*(a-a₀)+(θ*B₀+θ^2*V₀)*(Real.log m₀-Real.log mMin)/3
    have hL := mul_le_mul_of_nonneg_left (show a-a₀≤1+a-score s by
      have h := (abs_le.mp hInit).2; change score s-1≤a₀ at h; linarith only [h]) hθ
    linarith only [hL]
  have hQ' : trackingHit T ∅ (fun z => stop' z∨n≤z.index) Q n s≤C := by
    dsimp only at hQ
    simp only [neg_one_mul,neg_div] at hQ
    refine hQ.trans (Real.exp_le_exp.mpr ?_)
    change -θ*(a-1- -score s)+(θ*B₀+θ^2*V₀)*(Real.log m₀-Real.log mMin)/3 ≤
      -θ*(a-a₀)+(θ*B₀+θ^2*V₀)*(Real.log m₀-Real.log mMin)/3
    have hL := mul_le_mul_of_nonneg_left (show a-a₀≤a-1- -score s by
      have h := (abs_le.mp hInit).1; change -a₀≤score s-1 at h; linarith only [h]) hθ
    linarith only [hL]
  have hHit : (fun z => z.index≤n ∧ a≤|score z-1|) = (fun z => P z∨Q z) := by
    funext z
    apply propext
    rw [le_abs]
    simp only [P,Q]
    constructor
    · rintro ⟨hn,h|h⟩
      · exact Or.inl ⟨hn,by linarith⟩
      · exact Or.inr ⟨hn,by linarith⟩
    · rintro (⟨hn,h⟩ | ⟨hn,h⟩)
      · exact ⟨hn,Or.inl (by linarith)⟩
      · exact ⟨hn,Or.inr (by linarith)⟩
  have hStop (z : TrackingState) : ((stop z∨n≤z.index)∨P z) = (stop' z∨n≤z.index) := by
    apply propext
    simp only [stop']; tauto
  change trackingHit T ∅ (fun z => stop z∨n≤z.index) _ n s≤2*C
  rw [hHit,trackingHit_redundant_stop T ∅ _ P (fun z => P z∨Q z) (fun _ => Or.inl) n s]
  simp_rw [hStop]
  exact (trackingHit_or T ∅ (fun z => stop' z∨n≤z.index) P Q n s).trans (by linarith [hP',hQ'])

end JSP960.BookPrivateCavity

