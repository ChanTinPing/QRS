module

public import BookPrivateCavityBFLForwardSideAbs
public import RemovalTerminalLawEarlyTrackingBFLMomentTimeline
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators

private theorem trackingHit_horizon_redundant (T : Finset Offer) (F : Finset Edge)
    (G P : TrackingState→Prop) (N n : ℕ) (s : TrackingState) (h : s.index+n≤N) :
    trackingHit T F G P n s = trackingHit T F (fun z => G z ∨ N≤z.index) P n s := by
  induction n generalizing s with
  | zero => rw [trackingHit_zero,trackingHit_zero]
  | succ n ih =>
    by_cases hp : P s
    · rw [trackingHit_now T F G P _ _ hp,trackingHit_now T F _ P _ _ hp]
    by_cases hs : G s ∨ ¬(ordinaryChoices T s.graph F).Nonempty
    · rw [trackingHit_stop T F G P _ _ hp hs,trackingHit_stop T F _ P _ _ hp (by tauto)]
    have hi : ¬N≤s.index := by omega
    have hG : ¬G s := by tauto
    have hA : (ordinaryChoices T s.graph F).Nonempty := by tauto
    rw [trackingHit_go T F G P _ _ hp hG hA,trackingHit_go T F _ P _ _ hp (by tauto) hA]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    exact ih (trackingNext T F s u) (by change s.index+1+n≤N; omega)

set_option maxHeartbeats 2200000 in
/-- On the actual stopped path a pin exception gets charged exactly once, via its
finite time/alias union bound; the side martingale needs no extra pin premise. -/
theorem side_actual_normalized_abs_with_pin_charge {j N : ℕ}
    (F : ForwardSideFan j) (root : ℕ→Fin N) (A : Finset (Fin (j+1)→Fin N))
    (hA : A⊆sideCoreRoster F root)
    (T : Finset Offer) (good : ℕ→Graph→Prop)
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
    (hg : ∀ z : TrackingState,good z.index z.graph → z.index<n →
      (ordinaryChoices T z.graph ∅).Nonempty →
      z.graph.Nodup ∧ (z.graph.toFinset.card:ℝ)=m₀-3*(z.index:ℝ) ∧
      (∀ e∈z.graph,
        (1-eps)*(κ*(m₀-3*(z.index:ℝ))^2)≤((trackingWedges T z.graph e).card:ℝ) ∧
        ((trackingWedges T z.graph e).card:ℝ)≤(1+eps)*(κ*(m₀-3*(z.index:ℝ))^2)))
    (ε : ℝ) (hPin : ∀ i≤n, ∀ (pin : Fin (j+1)) (tip : Fin N),
      guardedHostMean T good (fun G => if xi*scale i <
        rootedExtCount (sidePinnedRoster F root pin tip) (sideImageTests F root) G then 1 else 0)
      i 0 s.graph≤ε) :
    let mMin := m₀-3*(n:ℝ);
    let q := F.edges.card;
    let B₀ := 48*(q:ℝ)*eps+24*(q:ℝ)^2/Dmin+36*(q:ℝ)^2/mMin;
    let V₀ := 72*(q:ℝ)*(3*((j+1:ℕ):ℝ)+1)*xi;
    let score (z : TrackingState) := rootedExtCount A (sideImageTests F root) z.graph/scale z.index;
    trackingHit T ∅ (fun z => ¬good z.index z.graph)
      (fun z => z.index≤n ∧ a≤|score z-1|) n s ≤
      2*Real.exp (-θ*(a-a₀)+(θ*B₀+θ^2*V₀)*(Real.log m₀-Real.log mMin)/3)+(n+1:ℝ)*((j+1:ℕ):ℝ)*(N:ℝ)*ε := by
  classical
  dsimp only
  let C : Finset (Fin (j+1) × Fin N) := Finset.univ
  let V (i : ℕ) (c : Fin (j+1)×Fin N) (G : Graph) :=
    xi*scale i < rootedExtCount (sidePinnedRoster F root c.1 c.2) (sideImageTests F root) G
  let Q (z : TrackingState) := ∃ ix∈Finset.range (n+1) ×ˢ C,
    z.index=ix.1 ∧ good z.index z.graph ∧ V ix.1 ix.2 z.graph
  let P (z : TrackingState) := z.index≤n ∧
    a≤|rootedExtCount A (sideImageTests F root) z.graph/scale z.index-1|
  let G (z : TrackingState) := ¬good z.index z.graph
  have hQ := guardedHostMean_union_time_pin T good V C n s h0 ε
    (fun i hi c _ => hPin i hi c.1 c.2)
  have hP := side_actual_normalized_abs_tail F root A hA T (fun z => G z ∨ Q z)
    n s m₀ κ eps xi Dmin θ a a₀ scale h0 hθ ha hInit hm hmLarge hκ hD hDmin hE hE1 hXi
    hS hSmin hScale hθsmall (by
      intro z hz hi hO
      have hzGood : good z.index z.graph := by
        classical
        exact Classical.not_not.mp (fun hb => hz (Or.inl hb))
      obtain ⟨hnd,hb,hc⟩ := hg z hzGood hi hO
      refine ⟨hnd,hb,hc,?_⟩
      intro pin tip
      apply le_of_not_gt
      intro hv
      apply hz
      refine Or.inr ⟨(z.index,pin,tip), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_univ _⟩,rfl,hzGood,hv⟩)
  dsimp only at hP
  rw [← trackingHit_horizon_redundant T ∅ (fun z => G z ∨ Q z) P n n s (by omega)] at hP
  have hh := trackingHit_split_new_guard T ∅ G P Q n s
  refine hh.trans (add_le_add hP ?_)
  convert hQ using 1
  simp [C, Finset.card_univ, Fintype.card_prod,mul_assoc]

end JSP960.BookPrivateCavity

