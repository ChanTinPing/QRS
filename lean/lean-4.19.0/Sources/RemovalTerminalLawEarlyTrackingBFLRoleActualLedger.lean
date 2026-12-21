module

public import RemovalTerminalLawEarlyTrackingBFLRoleActualStrip
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity
open scoped BigOperators

set_option maxHeartbeats 2400000 in
/-- The actual moving score has inward drift, once the physical role
ledger has been paid. No assumption on the normalized drift remains. -/
theorem bflRole_actual_signed_mean_from_ledger {N : ℕ}
    (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (c : LadderLetter) (hc : ladderStep s c=some t) (a b : Fin N)
    (M : ℕ) (γ m₀ ω σ : ℝ) (T : Finset Offer) (z : TrackingState)
    (h0 : 0<m₀) (hm : 3<bflStripMass m₀ z.index) (hω : 0<ω) (hσ : |σ|=1)
    (hnd : z.graph.Nodup) (hQ : (liveProposals T z.graph).Nonempty)
    (hLo : (1-1/(4*(t.edges.card:ℝ)))*ω≤σ*bflNoiseScore t s ht hs a b M γ m₀ z)
    (hUp : σ*bflNoiseScore t s ht hs a b M γ m₀ z≤ω) (F E : Edge→ℝ) :
    let U := t.edges \ s.edges
    let Q := ((liveProposals T z.graph).card:ℝ)
    let B := bflStripBarrier N M γ m₀ ω t z.index
    let rate := bflStripRate m₀ z.index
    let κ := rate*Q
    let q := bflStripRelativeCount N m₀ c z.index
    let q' := q*(1-rate)^U.card
    let W := (bflRootedCopies t ht.1 N a b z.graph:ℝ)
    let V := (bflRootedCopies s hs.1 N a b z.graph:ℝ)
    let X := W-q*V
    let RT ed := bflRoleNumerator t ht.1 N a b T z.graph ed
    let RS ed := bflRoleNumerator s hs.1 N a b T z.graph ed
    let O := bflRoleOverlap t ht.1 N a b T z.graph-q'*bflRoleOverlap s hs.1 N a b T z.graph
    (∀ j∈s.edges,|RT j-q*RS j-κ*X|≤E j) →
    (∀ j∈U,|RT j-κ*W-F j|≤E j) →
    (∀ j∈U,-(1+(1/64:ℝ))*rate*B*Q/3≤σ*F j) →
    ((∑ ed∈t.edges,E ed)/Q+q*(U.card.choose 2:ℝ)*rate^2*V+
        q*(U.card:ℝ)*rate*(∑ ed∈s.edges,RS ed)/Q+|O|/Q≤rate*B/64) →
    (∑ u∈ordinaryChoices T z.graph ∅,
      (σ*bflNoiseScore t s ht hs a b M γ m₀ (trackingNext T ∅ z u)-
        σ*bflNoiseScore t s ht hs a b M γ m₀ z))/((ordinaryChoices T z.graph ∅).card:ℝ)≤0 := by
  classical
  dsimp only
  intro hShared hTerminal hF hBudget
  let U := t.edges \ s.edges
  let B := bflStripBarrier N M γ m₀ ω t z.index
  let rate := bflStripRate m₀ z.index
  let q := bflStripRelativeCount N m₀ c z.index
  let q' := q*(1-rate)^U.card
  let W (G : Graph) := (bflRootedCopies t ht.1 N a b G:ℝ)
  let V (G : Graph) := (bflRootedCopies s hs.1 N a b G:ℝ)
  have hm' : 3<m₀-3*(z.index:ℝ) := hm
  have hp : 0<bflNoiseDensity m₀ z.index := div_pos (by linarith only [hm']) h0
  have hq : 0≤q := by unfold q bflStripRelativeCount; positivity
  have hh : 0<bflStripMass m₀ z.index := by linarith only [hm]
  have hx : 0≤rate := div_nonneg (by norm_num) hh.le
  have hx' : rate≤1 := (div_le_one (by linarith only [hm] : 0<bflStripMass m₀ z.index)).mpr hm.le
  have hMono := ladderStep_edges_mono s t c hc
  have hU := (bflRole_terminal_edge_count s t hs c hc).1
  have hY (u : Offer) : bflStripNumerator s t hs ht c a b m₀ (trackingNext T ∅ z u)=
      W (removeOffer z.graph u)-q'*V (removeOffer z.graph u) := by
    unfold bflStripNumerator bflStripRelativeCount W V q' q
    change _-(N:ℝ)*(bflNoiseDensity m₀ (z.index+1))^c.edgeCount*_=_
    rw [bflRole_noise_ratio_succ N m₀ z.index c.edgeCount h0 (by linarith only [hm']),hU]
    rfl
  have H := bflRole_full_mass_drift s t hs ht hMono N a b T z.graph hnd hQ q rate hq hx hx' F E hShared hTerminal
  refine bflRole_actual_signed_mean_from_raw s t hs ht c hc a b M γ m₀ ω σ T z
    h0 hm hω hσ hQ hLo hUp F hF ?_
  dsimp only
  simp_rw [hY]
  exact H.trans hBudget

end JSP960.RemovalTerminalLaw
