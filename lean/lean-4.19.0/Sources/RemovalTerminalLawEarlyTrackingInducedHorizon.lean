module

public import RemovalTerminalLawEarlyTrackingInducedUnion
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

theorem trackingHit_future_impossible (T : Finset Offer) (F : Finset Edge)
    (stop hit : TrackingState → Prop) (j : ℕ) (hj : ∀ z, hit z → z.index ≤ j)
    (n : ℕ) (s : TrackingState) (hs : j ≤ s.index) (hh : ¬hit s) :
    trackingHit T F stop hit n s = 0 := by
  induction n generalizing s with
  | zero => simp [trackingHit,trackingExpect_zero,trackingBit,hh]
  | succ n ih =>
    by_cases hs' : stop s ∨ ¬(ordinaryChoices T s.graph F).Nonempty
    · exact trackingHit_stop T F stop hit _ _ hh hs'
    · rw [trackingHit_go T F stop hit n s hh (by tauto) (by tauto)]
      have hsum : (∑ u ∈ ordinaryChoices T s.graph F,
          trackingHit T F stop hit n (trackingNext T F s u)) = 0 := by
        apply Finset.sum_eq_zero
        intro u _
        apply ih
        · change j ≤ s.index+1
          omega
        · intro hp
          have H := hj _ hp
          change s.index+1 ≤ j at H
          omega
      rw [hsum,zero_div]

/-- Truncating the computation at the last useful accepted index is exact.
The original external guard is unchanged. -/
theorem trackingHit_accepted_cutoff (T : Finset Offer) (F : Finset Edge)
    (stop hit : TrackingState → Prop) (j : ℕ) (hj : ∀ z, hit z → z.index ≤ j)
    (k h : ℕ) (s : TrackingState) (hkh : k ≤ h) (hcover : j ≤ s.index+k) :
    trackingHit T F stop hit h s =
      trackingHit T F (fun z => stop z ∨ j ≤ z.index) hit k s := by
  induction k generalizing h s with
  | zero =>
    by_cases hh : hit s
    · rw [trackingHit_now T F stop hit h s hh, trackingHit_now T F _ hit 0 s hh]
    · rw [trackingHit_future_impossible T F stop hit j hj h s (by omega) hh,
        trackingHit_stop T F _ hit 0 s hh (Or.inl (Or.inr (by omega)))]
  | succ k ih =>
    by_cases hh : hit s
    · rw [trackingHit_now T F stop hit h s hh, trackingHit_now T F _ hit _ s hh]
    by_cases hs : j ≤ s.index
    · rw [trackingHit_future_impossible T F stop hit j hj h s hs hh,
        trackingHit_stop T F _ hit _ s hh (Or.inl (Or.inr hs))]
    by_cases hs' : stop s ∨ ¬(ordinaryChoices T s.graph F).Nonempty
    · rw [trackingHit_stop T F stop hit h s hh hs',
        trackingHit_stop T F _ hit _ s hh (by tauto)]
    obtain ⟨l,rfl⟩ : ∃ l, h=l+1 := ⟨h-1,by omega⟩
    rw [trackingHit_go T F stop hit l s hh (by tauto) (by tauto),
      trackingHit_go T F _ hit k s hh (by tauto) (by tauto)]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    apply ih
    · omega
    · change j ≤ s.index+1+k
      omega


/-- On one stopped real prefix, simultaneous induced-set bounds evaluate
each set at the actual density of its own accepted index. -/
theorem inducedTracking_hit_all_times_sizes (T : Finset Offer) (V : Finset ℕ)
    (stop : TrackingState → Prop) (m₀ δ : ℝ) (n : ℕ) (s : TrackingState)
    (hV : 1 ≤ V.card)
    (hm₀ : 0 < m₀) (hm : 3 ≤ m₀-3*(n:ℝ)) (h0 : s.index=0)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hδlog : δ*(Real.log m₀ - Real.log (m₀-3*(n:ℝ))) ≤ 1/64)
    (hgood : ∀ z, ¬stop z → z.index < n → z.graph.Nodup ∧
      (z.graph.toFinset.card:ℝ)=m₀-3*(z.index:ℝ) ∧
      ∃ D > 0, ∀ e ∈ z.graph, (1-δ)*D ≤ ((trackingWedges T z.graph e).card:ℝ) ∧
        ((trackingWedges T z.graph e).card:ℝ) ≤ (1+δ)*D) :
    let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀;
    let I := Finset.range (n+1) ×ˢ Finset.Icc 2 V.card;
    trackingHit T ∅ stop (fun z => ∃ ix ∈ I, z.index=ix.1 ∧
      ∃ U ∈ V.powersetCard ix.2, 2*p ix.1*(ix.2:ℝ)^2+
        1728*(ix.2:ℝ)*Real.log V.card ≤ (inducedTrackCount (inducedGuardEdges U) z.graph:ℝ))
      n s ≤ ((n:ℝ)+1)*V.card*Real.exp (-4*Real.log V.card) := by
  let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀
  let I := Finset.range (n+1) ×ˢ Finset.Icc 2 V.card
  let P (ix : ℕ × ℕ) (z : TrackingState) := z.index=ix.1 ∧
      ∃ U ∈ V.powersetCard ix.2, 2*p ix.1*(ix.2:ℝ)^2+
        1728*(ix.2:ℝ)*Real.log V.card ≤ (inducedTrackCount (inducedGuardEdges U) z.graph:ℝ)
  have hv : (1:ℝ) ≤ V.card := by exact_mod_cast hV
  have hlog := Real.log_nonneg hv
  have H := trackingHit_union I T ∅ stop P n s
  refine H.trans ?_
  have hd (ix : ℕ × ℕ) (hi : ix ∈ I) :
      trackingHit T ∅ stop (P ix) n s ≤ Real.exp (-4*Real.log V.card) := by
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hi
    have hij : ix.1 ≤ n := by have := Finset.mem_range.mp h1; omega
    have hix : (2:ℝ) ≤ (ix.2:ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp h2).1
    have hir : (ix.1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hij
    have hmj : 3 ≤ m₀-3*(ix.1:ℝ) := by linarith
    have hpi : 0 < p ix.1 := div_pos (by linarith) hm₀
    have hδj : δ*(Real.log m₀ - Real.log (m₀-3*(ix.1:ℝ))) ≤ 1/64 := by
      have hj := Real.log_le_log (show 0 < m₀-3*(n:ℝ) by linarith)
        (show m₀-3*(n:ℝ) ≤ m₀-3*(ix.1:ℝ) by linarith)
      have hm' := mul_le_mul_of_nonneg_left
        (show Real.log m₀ - Real.log (m₀-3*(ix.1:ℝ)) ≤
          Real.log m₀ - Real.log (m₀-3*(n:ℝ)) by linarith) hδ
      exact hm'.trans hδlog
    rw [trackingHit_accepted_cutoff T ∅ stop (P ix) ix.1
      (fun _ hz => hz.1.le) ix.1 n s hij (by omega)]
    let Q (z : TrackingState) := ∃ U ∈ V.powersetCard ix.2, z.index ≤ ix.1 ∧
      2*(ix.2:ℝ)^2+1728*(ix.2:ℝ)*Real.log V.card/p ix.1 ≤
        (inducedTrackCount (inducedGuardEdges U) z.graph:ℝ)/p z.index
    have hPQ : ∀ z, P ix z → Q z := by
      rintro z ⟨hzi,U,hU,hYu⟩
      refine ⟨U,hU,hzi.le,?_⟩
      rw [hzi]
      apply (le_div_iff₀ hpi).mpr
      have he : (2*(ix.2:ℝ)^2+1728*(ix.2:ℝ)*Real.log V.card/p ix.1)*p ix.1 =
          2*p ix.1*(ix.2:ℝ)^2+1728*(ix.2:ℝ)*Real.log V.card := by
        rw [add_mul,div_mul_cancel₀ _ hpi.ne']
        ring
      rw [he]
      exact hYu
    have hb := inducedTracking_hit_vertex_sets T V stop m₀ δ ix.1 ix.2 s hV hm₀
      hmj h0 hδ hδ' hδj (fun z hz hzi => hgood z hz (hzi.trans_le hij))
    have hs := trackingHit_mono T ∅ (fun z => stop z ∨ ix.1 ≤ z.index)
      (P ix) Q hPQ ix.1 s
    have he : -2*(ix.2:ℝ)*Real.log V.card ≤ -4*Real.log V.card := by
      have hh := mul_le_mul_of_nonneg_right hix hlog
      nlinarith only [hh]
    exact hs.trans (hb.trans (Real.exp_le_exp.mpr he))
  have hcard : (I.card:ℝ) ≤ ((n:ℝ)+1)*V.card := by
    have hsub : Finset.Icc 2 V.card ⊆ Finset.Icc 1 V.card := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hx).1; omega,
        (Finset.mem_Icc.mp hx).2⟩
    have hci : (Finset.Icc 2 V.card).card ≤ V.card := by
      exact (Finset.card_le_card hsub).trans (by simp)
    have HI : I.card ≤ (n+1)*V.card := by
      simp only [I,Finset.card_product,Finset.card_range]
      exact Nat.mul_le_mul_left _ hci
    exact_mod_cast HI
  calc
    _ ≤ ∑ _ix ∈ I, Real.exp (-4*Real.log V.card) := Finset.sum_le_sum hd
    _ = (I.card:ℝ)*Real.exp (-4*Real.log V.card) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)

end JSP960.RemovalTerminalLaw
