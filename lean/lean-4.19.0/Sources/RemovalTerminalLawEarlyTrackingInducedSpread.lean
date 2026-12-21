module

public import RemovalTerminalLawEarlyTrackingInducedUnion
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

/-- Weight each real induced vertex-neighborhood bound by its actual
maximum seed degree, rather than the ambient number of vertices. -/
theorem actual_induced_seed_overlap (T : Finset Offer) (F : Finset Edge)
    (V : Finset ℕ) (G : Graph) (p ell D : ℝ)
    (hF : ∀ e ∈ F, e.1 < e.2 ∧ e.1 ∈ V ∧ e.2 ∈ V)
    (hG : ∀ e ∈ G, e.1 < e.2)
    (hp : 0 ≤ p) (hell : 0 ≤ ell)
    (hdegree : ∀ v ∈ V, ((seedNeighborSet F V v).card:ℝ) ≤ D)
    (hind : ∀ U ⊆ V, 2 ≤ U.card →
      (inducedTrackCount (inducedGuardEdges U) G:ℝ) ≤ 2*p*(U.card:ℝ)^2+ell*U.card) :
    (liveSeedOverlap T F G:ℝ) ≤ 2*(F.card:ℝ)*(2*p*D+ell) := by
  have hV (x y : ℕ) (he : canonicalEdge x y ∈ F) : x ∈ V := by
    obtain ⟨_,h1,h2⟩ := hF _ he
    by_cases hxy : x ≤ y
    · simpa [canonicalEdge,min_eq_left hxy] using h1
    · simpa [canonicalEdge,max_eq_left (le_of_not_ge hxy)] using h2
  have h₁ : (liveSeedOverlap T F G:ℝ) ≤
      ∑ v ∈ V, ((seedLinkChords F G v).card:ℝ) := by
    exact_mod_cast liveSeedOverlap_le_linkChords T F G V hV
  have hhs : (∑ v ∈ V, ((seedNeighborSet F V v).card:ℝ)) = 2*(F.card:ℝ) := by
    exact_mod_cast seedNeighborSet_handshake F V hF
  have hb (v : ℕ) (hv : v ∈ V) :
      ((seedLinkChords F G v).card:ℝ) ≤ (2*p*D+ell)*((seedNeighborSet F V v).card:ℝ) := by
    let U := seedNeighborSet F V v
    rw [seedLinkChords_card_inducedGuard F V G v hF hG]
    change (inducedTrackCount (inducedGuardEdges U) G:ℝ) ≤ (2*p*D+ell)*U.card
    have hD : (U.card:ℝ) ≤ D := hdegree v hv
    have hD0 : 0 ≤ D := (Nat.cast_nonneg _).trans hD
    by_cases hU : 2 ≤ U.card
    · have hsub : U ⊆ V := Finset.filter_subset _ V
      have hm := mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg U.card : 0 ≤ (U.card:ℝ))
      have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*p by positivity)
      exact (hind U hsub hU).trans (by nlinarith only [hh])
    · have hzero : inducedGuardEdges U = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        have ⟨heU,helt⟩ := Finset.mem_filter.mp he
        have ⟨h1,h2⟩ := Finset.mem_product.mp heU
        have hs : ({e.1,e.2}:Finset ℕ) ⊆ U := by
          intro x hx
          simp only [Finset.mem_insert,Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hs
        have hne := Nat.ne_of_lt helt
        simp [hne] at hc
        omega
      simp [inducedTrackCount,hzero]
      positivity
  calc
    _ ≤ ∑ v ∈ V, ((seedLinkChords F G v).card:ℝ) := h₁
    _ ≤ ∑ v ∈ V, (2*p*D+ell)*((seedNeighborSet F V v).card:ℝ) := Finset.sum_le_sum hb
    _ = _ := by rw [← Finset.mul_sum,hhs]; ring

/-- The actual (non-suppressed) relative seed-spread bound needs only the
two real good-prefix guards and a seed maximum degree. -/
theorem guarded_seed_spread_upper_induced (T : Finset Offer) (F : Finset Edge)
    (V : Finset ℕ) (hF : ∀ e ∈ F, e.1 < e.2 ∧ e.1 ∈ V ∧ e.2 ∈ V)
    (good : ℕ → Graph → Prop) (g : Graph) (m₀ ε D ell : ℝ) (n : ℕ)
    (hm : 0 < m₀-3*(n:ℝ)) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hell : 0 ≤ ell)
    (hdegree : ∀ v ∈ V, ((seedNeighborSet F V v).card:ℝ) ≤ D)
    (hgood : ∀ i G, good i G → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧ (∀ e ∈ G, e.1 < e.2) ∧
      ∃ Y δ p : ℝ, 0 < Y ∧ 0 ≤ δ ∧ 0 ≤ p ∧
        (∀ e ∈ G, (1-δ)*Y ≤ ((trackingWedges T G e).card:ℝ) ∧
          ((trackingWedges T G e).card:ℝ) ≤ (1+δ)*Y) ∧
        (∀ U ⊆ V, 2 ≤ U.card →
          (inducedTrackCount (inducedGuardEdges U) G:ℝ) ≤ 2*p*(U.card:ℝ)^2+ell*U.card) ∧
        2*δ*(F.card:ℝ)*Y+2*(F.card:ℝ)*(2*p*D+ell) ≤ ε*(F.card:ℝ)*Y) :
    let p := (m₀-3*(n:ℝ))/m₀;
    guardedSeedSurvival T F good n 0 g ≤
      p ^ F.card * Real.exp
        ((F.card:ℝ)* (ε*(Real.log m₀-Real.log (m₀-3*(n:ℝ)))+
          3/(m₀-3*(n:ℝ)))) := by
  apply guarded_seed_spread_upper_liveOverlap T F good g m₀ ε n hm hε hε'
  intro i G hg
  obtain ⟨hn,he,hne,hG,Y,δ,p,hY,hδ,hp,hcal,hind,hrel⟩ := hgood i G hg
  have h := actual_induced_seed_overlap T F V G p ell D hF hG hp hell hdegree hind
  exact ⟨hn,he,hne,Y,δ,hY,hδ,hcal,(add_le_add_right h _).trans hrel⟩

end JSP960.RemovalTerminalLaw
