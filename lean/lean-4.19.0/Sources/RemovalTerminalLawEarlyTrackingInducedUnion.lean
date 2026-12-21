module

public import RemovalTerminalLawEarlyTrackingInducedSum
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

/-- Canonically oriented edges internal to a vertex set. -/
def inducedGuardEdges (U : Finset ℕ) : Finset Edge :=
  (U ×ˢ U).filter fun e => e.1 < e.2

theorem inducedGuardEdges_card_le (U : Finset ℕ) :
    (inducedGuardEdges U).card ≤ U.card^2 := by
  simpa [inducedGuardEdges, pow_two] using
    (Finset.card_filter_le (U ×ˢ U) (fun e : Edge => e.1 < e.2))

/-- A single deterministic density horizon, simultaneously all induced sets
of a fixed size. The stopping guard is common, including all its bad paths. -/
theorem inducedTracking_hit_vertex_sets (T : Finset Offer) (V : Finset ℕ)
    (stop : TrackingState → Prop) (m₀ δ : ℝ) (n x : ℕ) (s : TrackingState)
    (hV : 1 ≤ V.card)
    (hm₀ : 0 < m₀) (hm : 3 ≤ m₀-3*(n:ℝ)) (h0 : s.index=0)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hδlog : δ*(Real.log m₀ - Real.log (m₀-3*(n:ℝ))) ≤ 1/64)
    (hgood : ∀ z, ¬stop z → z.index < n → z.graph.Nodup ∧
      (z.graph.toFinset.card:ℝ)=m₀-3*(z.index:ℝ) ∧
      ∃ D > 0, ∀ e ∈ z.graph, (1-δ)*D ≤ ((trackingWedges T z.graph e).card:ℝ) ∧
        ((trackingWedges T z.graph e).card:ℝ) ≤ (1+δ)*D) :
    let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀;
    let a := 2*(x:ℝ)^2+1728*(x:ℝ)*Real.log V.card/p n;
    trackingHit T ∅ (fun z => stop z ∨ n ≤ z.index)
      (fun z => ∃ U ∈ V.powersetCard x, z.index ≤ n ∧
          a ≤ (inducedTrackCount (inducedGuardEdges U) z.graph:ℝ)/p z.index)
      n s ≤ Real.exp (-2*(x:ℝ)*Real.log V.card) := by
  let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀
  let a := 2*(x:ℝ)^2+1728*(x:ℝ)*Real.log V.card/p n
  have hpn : 0 < p n := div_pos (by linarith) hm₀
  have hv : (1:ℝ) ≤ V.card := by exact_mod_cast hV
  have hlog := Real.log_nonneg hv
  have hbonus : 0 ≤ 1728*(x:ℝ)*Real.log V.card/p n := by positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : -a*p n/576 ≤ -3*(x:ℝ)*Real.log V.card := by
    dsimp [a]
    have hcancel : (1728*(x:ℝ)*Real.log V.card/p n)*p n =
        1728*(x:ℝ)*Real.log V.card := div_mul_cancel₀ _ hpn.ne'
    nlinarith only [hcancel, show 0 ≤ (x:ℝ)^2*p n by positivity]
  let P (U : Finset ℕ) (z : TrackingState) := z.index ≤ n ∧
    a ≤ (inducedTrackCount (inducedGuardEdges U) z.graph:ℝ)/p z.index
  have huni := trackingHit_union (V.powersetCard x) T ∅
    (fun z => stop z ∨ n ≤ z.index) P n s
  refine huni.trans ?_
  have hind (U : Finset ℕ) (hU : U ∈ V.powersetCard x) :
      trackingHit T ∅ (fun z => stop z ∨ n ≤ z.index) (P U) n s ≤
        Real.exp (-3*(x:ℝ)*Real.log V.card) := by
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
  have hc : ((V.powersetCard x).card:ℝ) ≤ Real.exp ((x:ℝ)*Real.log V.card) := by
    rw [Finset.card_powersetCard, Real.exp_natCast_mul,
      Real.exp_log (show 0 < (V.card:ℝ) by linarith)]
    exact_mod_cast Nat.choose_le_pow V.card x
  calc
    _ ≤ ∑ _U ∈ V.powersetCard x, Real.exp (-3*(x:ℝ)*Real.log V.card) :=
      Finset.sum_le_sum hind
    _ = ((V.powersetCard x).card:ℝ) * Real.exp (-3*(x:ℝ)*Real.log V.card) := by simp
    _ ≤ Real.exp ((x:ℝ)*Real.log V.card) * Real.exp (-3*(x:ℝ)*Real.log V.card) :=
      mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring


private theorem edge_endpoint_mem_of_seed (F : Finset Edge) (V : Finset ℕ)
    (hF : ∀ e ∈ F, e.1 < e.2 ∧ e.1 ∈ V ∧ e.2 ∈ V)
    (v w : ℕ) (h : canonicalEdge v w ∈ F) : w ∈ V := by
  obtain ⟨_,h1,h2⟩ := hF _ h
  by_cases hvw : v ≤ w
  · simpa [canonicalEdge,max_eq_right hvw] using h2
  · simpa [canonicalEdge,min_eq_right (le_of_not_ge hvw)] using h1

/-- The live triangle overlap at a seed vertex counts actual induced edges
of precisely the seed-neighbor set, not an auxiliary random graph. -/
theorem seedLinkChords_eq_inducedGuard (F : Finset Edge) (V : Finset ℕ)
    (G : Graph) (v : ℕ)
    (hF : ∀ e ∈ F, e.1 < e.2 ∧ e.1 ∈ V ∧ e.2 ∈ V)
    (hG : ∀ e ∈ G, e.1 < e.2) :
    seedLinkChords F G v = G.toFinset ∩ inducedGuardEdges (seedNeighborSet F V v) := by
  ext e
  simp only [seedLinkChords,Finset.mem_filter,Finset.mem_inter,inducedGuardEdges,
    Finset.mem_product,seedNeighborSet,List.mem_toFinset]
  constructor
  · rintro ⟨hg,he₁,he₂⟩
    exact ⟨hg,⟨⟨edge_endpoint_mem_of_seed F V hF v e.1 he₁,he₁⟩,
      ⟨edge_endpoint_mem_of_seed F V hF v e.2 he₂,he₂⟩⟩,hG _ hg⟩
  · rintro ⟨hg,⟨⟨_,he₁⟩,⟨_,he₂⟩⟩,_⟩
    exact ⟨hg,he₁,he₂⟩

theorem seedLinkChords_card_inducedGuard (F : Finset Edge) (V : Finset ℕ)
    (G : Graph) (v : ℕ)
    (hF : ∀ e ∈ F, e.1 < e.2 ∧ e.1 ∈ V ∧ e.2 ∈ V)
    (hG : ∀ e ∈ G, e.1 < e.2) :
    (seedLinkChords F G v).card =
      inducedTrackCount (inducedGuardEdges (seedNeighborSet F V v)) G := by
  rw [seedLinkChords_eq_inducedGuard F V G v hF hG,inducedTrackCount]

end JSP960.RemovalTerminalLaw
