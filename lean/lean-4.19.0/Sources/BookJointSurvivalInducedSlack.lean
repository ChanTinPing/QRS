module

public import BookJointSurvivalSharedInducedGate
@[expose] public section

/-! The old logarithmic margin gives a high-probability envelope but
is not enough to transfer a *relative* lower for a growing book.
Running the same stopped exponential proof with a larger entropy
margin is cheap in the padded spread exponent. -/

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators
theorem inducedTracking_hit_vertex_sets_slack (T : Finset Offer) (V : Finset ℕ)
    (stop : TrackingState → Prop) (m₀ δ : ℝ) (n x : ℕ) (s : TrackingState)
    (τ : ℝ) (hV : 1 ≤ V.card) (hτ : Real.log V.card ≤ τ)
    (hm₀ : 0 < m₀) (hm : 3 ≤ m₀-3*(n:ℝ)) (h0 : s.index=0)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hδlog : δ*(Real.log m₀ - Real.log (m₀-3*(n:ℝ))) ≤ 1/64)
    (hgood : ∀ z, ¬stop z → z.index < n → z.graph.Nodup ∧
      (z.graph.toFinset.card:ℝ)=m₀-3*(z.index:ℝ) ∧
      ∃ D > 0, ∀ e ∈ z.graph, (1-δ)*D ≤ ((trackingWedges T z.graph e).card:ℝ) ∧
        ((trackingWedges T z.graph e).card:ℝ) ≤ (1+δ)*D) :
    let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀;
    let a := 2*(x:ℝ)^2+1728*(x:ℝ)*τ/p n;
    trackingHit T ∅ (fun z => stop z ∨ n ≤ z.index)
      (fun z => ∃ U ∈ V.powersetCard x, z.index ≤ n ∧
          a ≤ (inducedTrackCount (inducedGuardEdges U) z.graph:ℝ)/p z.index)
      n s ≤ Real.exp (-2*(x:ℝ)*τ) := by
  let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀
  let a := 2*(x:ℝ)^2+1728*(x:ℝ)*τ/p n
  have hpn : 0 < p n := div_pos (by linarith) hm₀
  have hv : (1:ℝ) ≤ V.card := by exact_mod_cast hV
  have hlog := (Real.log_nonneg hv).trans hτ
  have hbonus : 0 ≤ 1728*(x:ℝ)*τ/p n := by positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : -a*p n/576 ≤ -3*(x:ℝ)*τ := by
    dsimp [a]
    have hcancel : (1728*(x:ℝ)*τ/p n)*p n =
        1728*(x:ℝ)*τ := div_mul_cancel₀ _ hpn.ne'
    nlinarith only [hcancel, show 0 ≤ (x:ℝ)^2*p n by positivity]
  let P (U : Finset ℕ) (z : TrackingState) := z.index ≤ n ∧
    a ≤ (inducedTrackCount (inducedGuardEdges U) z.graph:ℝ)/p z.index
  have huni := trackingHit_union (V.powersetCard x) T ∅
    (fun z => stop z ∨ n ≤ z.index) P n s
  refine huni.trans ?_
  have hind (U : Finset ℕ) (hU : U ∈ V.powersetCard x) :
      trackingHit T ∅ (fun z => stop z ∨ n ≤ z.index) (P U) n s ≤
        Real.exp (-3*(x:ℝ)*τ) := by
    have hcard := (Finset.mem_powersetCard.mp hU).2
    have hc : inducedTrackCount (inducedGuardEdges U) s.graph ≤ x^2 := by
      refine (Finset.card_le_card Finset.inter_subset_right).trans ?_
      simpa [hcard] using inducedGuardEdges_card_le U
    have hcr : (inducedTrackCount (inducedGuardEdges U) s.graph:ℝ) ≤ (x:ℝ)^2 :=
      by exact_mod_cast hc
    have hi : (inducedTrackCount (inducedGuardEdges U) s.graph:ℝ) ≤ a/2 := by
      dsimp [a]
      linarith
    exact (inducedTracking_hit_exponential T (inducedGuardEdges U) stop m₀ δ a n s
      hm₀ hm h0 hδ hδ' ha hδlog hi hgood).trans (Real.exp_le_exp.mpr hb)
  have hc : ((V.powersetCard x).card:ℝ) ≤ Real.exp ((x:ℝ)*τ) := by
    calc
      _ ≤ Real.exp ((x:ℝ)*Real.log V.card) := by
        rw [Finset.card_powersetCard, Real.exp_natCast_mul,
          Real.exp_log (show 0 < (V.card:ℝ) by linarith)]
        exact_mod_cast Nat.choose_le_pow V.card x
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ _U ∈ V.powersetCard x, Real.exp (-3*(x:ℝ)*τ) :=
      Finset.sum_le_sum hind
    _ = ((V.powersetCard x).card:ℝ) * Real.exp (-3*(x:ℝ)*τ) := by simp
    _ ≤ Real.exp ((x:ℝ)*τ) * Real.exp (-3*(x:ℝ)*τ) :=
      mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring



theorem inducedTracking_hit_all_times_sizes_slack (T : Finset Offer) (V : Finset ℕ)
    (stop : TrackingState → Prop) (m₀ δ : ℝ) (n : ℕ) (s : TrackingState)
    (τ : ℝ) (hV : 1 ≤ V.card) (hτ : Real.log V.card ≤ τ)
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
        1728*(ix.2:ℝ)*τ ≤ (inducedTrackCount (inducedGuardEdges U) z.graph:ℝ))
      n s ≤ ((n:ℝ)+1)*V.card*Real.exp (-4*τ) := by
  let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀
  let I := Finset.range (n+1) ×ˢ Finset.Icc 2 V.card
  let P (ix : ℕ × ℕ) (z : TrackingState) := z.index=ix.1 ∧
      ∃ U ∈ V.powersetCard ix.2, 2*p ix.1*(ix.2:ℝ)^2+
        1728*(ix.2:ℝ)*τ ≤ (inducedTrackCount (inducedGuardEdges U) z.graph:ℝ)
  have hv : (1:ℝ) ≤ V.card := by exact_mod_cast hV
  have hlog := (Real.log_nonneg hv).trans hτ
  have H := trackingHit_union I T ∅ stop P n s
  refine H.trans ?_
  have hd (ix : ℕ × ℕ) (hi : ix ∈ I) :
      trackingHit T ∅ stop (P ix) n s ≤ Real.exp (-4*τ) := by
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
      2*(ix.2:ℝ)^2+1728*(ix.2:ℝ)*τ/p ix.1 ≤
        (inducedTrackCount (inducedGuardEdges U) z.graph:ℝ)/p z.index
    have hPQ : ∀ z, P ix z → Q z := by
      rintro z ⟨hzi,U,hU,hYu⟩
      refine ⟨U,hU,hzi.le,?_⟩
      rw [hzi]
      apply (le_div_iff₀ hpi).mpr
      have he : (2*(ix.2:ℝ)^2+1728*(ix.2:ℝ)*τ/p ix.1)*p ix.1 =
          2*p ix.1*(ix.2:ℝ)^2+1728*(ix.2:ℝ)*τ := by
        rw [add_mul,div_mul_cancel₀ _ hpi.ne']
        ring
      rw [he]
      exact hYu
    have hb := inducedTracking_hit_vertex_sets_slack T V stop m₀ δ ix.1 ix.2 s τ hV hτ hm₀
      hmj h0 hδ hδ' hδj (fun z hz hzi => hgood z hz (hzi.trans_le hij))
    have hs := trackingHit_mono T ∅ (fun z => stop z ∨ ix.1 ≤ z.index)
      (P ix) Q hPQ ix.1 s
    have he : -2*(ix.2:ℝ)*τ ≤ -4*τ := by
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
    _ ≤ ∑ _ix ∈ I, Real.exp (-4*τ) := Finset.sum_le_sum hd
    _ = (I.card:ℝ)*Real.exp (-4*τ) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)


end JSP960.RemovalTerminalLaw

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.CodegreeMomentAssembly
open scoped BigOperators
noncomputable section

def badInducedSetWithSlack (V : Finset ℕ) (steps : ℕ) (m₀ τ : ℝ) (i : ℕ) (G : Graph) : Prop :=
  i ≤ steps ∧ ∃ U : Finset ℕ, U ⊆ V ∧ 2 ≤ U.card ∧
    2*((m₀-3*(i:ℝ))/m₀)*(U.card:ℝ)^2 +
      1728*(U.card:ℝ)*τ ≤ (inducedTrackCount (inducedGuardEdges U) G:ℝ)

set_option maxHeartbeats 800000 in
theorem actual_rank_induced_gate_slack_cost (T : Finset Offer) (V : Finset ℕ)
    (steps : ℕ) (g : Graph) (hg : g.Nodup) (base : ℕ → Graph → Prop)
    (m₀ δ τ : ℝ) (hV : 1 ≤ V.card) (hτ : Real.log V.card ≤ τ)
    (hm₀ : 0 < m₀) (hm : 3 ≤ m₀-3*(steps:ℝ))
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hδlog : δ*(Real.log m₀ - Real.log (m₀-3*(steps:ℝ))) ≤ 1/64)
    (hgood : ∀ i G, base i G → i < steps → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧
      ∃ D > 0, ∀ e ∈ G, (1-δ)*D ≤ ((trackingWedges T G e).card:ℝ) ∧
        ((trackingWedges T G e).card:ℝ) ≤ (1+δ)*D) :
    prob (actualRankLaw T) (fun r => actualRankGate T steps g base r &&
      !actualRankGate T steps g (fun i H => base i H ∧ ¬badInducedSetWithSlack V steps m₀ τ i H) r) ≤
      ((steps:ℝ)+1)*V.card*Real.exp (-4*τ) := by
  let z : TrackingState := ⟨g,0,fun _ => 0,fun _ => 0⟩
  let stop : TrackingState → Prop := fun v => ¬base v.index v.graph
  let I := Finset.range (steps+1) ×ˢ Finset.Icc 2 V.card
  let P (v : TrackingState) := ∃ ix ∈ I, v.index=ix.1 ∧
    ∃ U ∈ V.powersetCard ix.2,
      2*((m₀-3*(ix.1:ℝ))/m₀)*(ix.2:ℝ)^2+
        1728*(ix.2:ℝ)*τ ≤ (inducedTrackCount (inducedGuardEdges U) v.graph:ℝ)
  have hb : ∀ v, badInducedSetWithSlack V steps m₀ τ v.index v.graph → P v := by
    rintro v ⟨hi,U,hUV,hMin,hMax⟩
    refine ⟨(v.index,U.card),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
       Finset.mem_Icc.mpr ⟨hMin,Finset.card_le_card hUV⟩⟩,rfl,U,Finset.mem_powersetCard.mpr ⟨hUV,rfl⟩,hMax⟩
  have hq : ∀ v, ¬stop v → v.index < steps → v.graph.Nodup ∧
      (v.graph.toFinset.card:ℝ)=m₀-3*(v.index:ℝ) ∧
      ∃ D > 0, ∀ e ∈ v.graph, (1-δ)*D ≤ ((trackingWedges T v.graph e).card:ℝ) ∧
        ((trackingWedges T v.graph e).card:ℝ) ≤ (1+δ)*D := by
    intro v hv hstep
    exact hgood _ _ (Classical.byContradiction hv) hstep
  have hB := inducedTracking_hit_all_times_sizes_slack T V stop m₀ δ steps z τ hV hτ hm₀ hm rfl hδ hδ' hδlog hq
  apply (actual_rank_lost_guard_le_tracking T steps g hg base
    (badInducedSetWithSlack V steps m₀ τ) (fun _ => 0) (fun _ => 0)).trans
  exact (trackingHit_mono T ∅ stop _ P hb steps z).trans hB

end
end JSP960.BookJointSurvival.Timeline
