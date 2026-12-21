module

public import RemovalTerminalLawEarlyTrackingBFLRoleScoreDrift
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity
open scoped BigOperators

noncomputable def bflStripMass (m₀ : ℝ) (i : ℕ) : ℝ := m₀-3*(i:ℝ)

noncomputable def bflStripRate (m₀ : ℝ) (i : ℕ) : ℝ := 3/bflStripMass m₀ i

noncomputable def bflStripRelativeCount (N : ℕ) (m₀ : ℝ) (c : LadderLetter) (i : ℕ) : ℝ :=
  (N:ℝ)*(bflNoiseDensity m₀ i)^c.edgeCount

noncomputable def bflStripNumerator {N : ℕ} (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (c : LadderLetter) (a b : Fin N) (m₀ : ℝ) (z : TrackingState) : ℝ :=
  (bflRootedCopies t ht.1 N a b z.graph:ℝ)-
    bflStripRelativeCount N m₀ c z.index*(bflRootedCopies s hs.1 N a b z.graph:ℝ)

noncomputable def bflStripBarrier (N M : ℕ) (γ m₀ ω : ℝ) (t : LadderState) (i : ℕ) : ℝ :=
  ω*bflNoiseZeta N M γ m₀ i*bflNoiseScale t N m₀ i

set_option maxHeartbeats 2200000 in
theorem bflRole_actual_signed_mean_from_raw {N : ℕ}
    (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (c : LadderLetter) (hc : ladderStep s c=some t) (a b : Fin N)
    (M : ℕ) (γ m₀ ω σ : ℝ) (T : Finset Offer) (z : TrackingState)
    (h0 : 0<m₀) (hm : 3<bflStripMass m₀ z.index) (hω : 0<ω) (hσ : |σ|=1)
    (hQ : (liveProposals T z.graph).Nonempty)
    (hLo : (1-1/(4*(t.edges.card:ℝ)))*ω≤σ*bflNoiseScore t s ht hs a b M γ m₀ z)
    (hUp : σ*bflNoiseScore t s ht hs a b M γ m₀ z≤ω)
    (F : Edge→ℝ) :
    let U := t.edges \ s.edges
    let Q := ((liveProposals T z.graph).card:ℝ)
    let B := bflStripBarrier N M γ m₀ ω t z.index
    let rate := bflStripRate m₀ z.index
    let X := bflStripNumerator s t hs ht c a b m₀ z
    let Y := fun u => bflStripNumerator s t hs ht c a b m₀ (trackingNext T ∅ z u)
    (∀ j∈U,-(1+(1/64:ℝ))*rate*B*Q/3≤σ*F j) →
    |(∑ u∈liveProposals T z.graph,(Y u-X))/Q+rate*(t.edges.card:ℝ)*X+
      (∑ j∈U,F j)/Q|≤rate*B/64 →
    (∑ u∈ordinaryChoices T z.graph ∅,
      (σ*bflNoiseScore t s ht hs a b M γ m₀ (trackingNext T ∅ z u)-
        σ*bflNoiseScore t s ht hs a b M γ m₀ z))/((ordinaryChoices T z.graph ∅).card:ℝ)≤0 := by
  classical
  dsimp only
  intro hTerm hRaw
  let P := liveProposals T z.graph
  let U := t.edges \ s.edges
  let B := bflStripBarrier N M γ m₀ ω t z.index
  let B' := bflStripBarrier N M γ m₀ ω t (z.index+1)
  let R := bflStripRate m₀ z.index
  let X := bflStripNumerator s t hs ht c a b m₀ z
  let Y := fun u => bflStripNumerator s t hs ht c a b m₀ (trackingNext T ∅ z u)
  let S := fun z' => σ*bflNoiseScore t s ht hs a b M γ m₀ z'
  let C (i : ℕ) := bflNoiseZeta N M γ m₀ i*bflNoiseScale t N m₀ i
  have hN : 0<(N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  have hm' : 3<m₀-3*(z.index:ℝ) := hm
  have hp : 0<bflNoiseDensity m₀ z.index := div_pos (by linarith only [hm']) h0
  have hp' : 0<bflNoiseDensity m₀ (z.index+1) := by
    unfold bflNoiseDensity
    push_cast
    exact div_pos (by linarith only [hm']) h0
  have hC (i : ℕ) (h : 0<bflNoiseDensity m₀ i) : 0<C i := by
    dsimp [C,bflNoiseZeta,bflNoiseScale]; positivity
  have hC₀ := hC z.index hp
  have hC₁ := hC (z.index+1) hp'
  have hB : 0<B := by
    change 0<ω*bflNoiseZeta N M γ m₀ z.index*bflNoiseScale t N m₀ z.index
    rw [mul_assoc]
    exact mul_pos hω hC₀
  have hB' : 0<B' := by
    change 0<ω*bflNoiseZeta N M γ m₀ (z.index+1)*bflNoiseScale t N m₀ (z.index+1)
    rw [mul_assoc]
    exact mul_pos hω hC₁
  have hCrd := bflRole_terminal_edge_count s t hs c hc
  have hU : U ⊆ t.edges := Finset.sdiff_subset
  have hE : 1≤t.edges.card := hCrd.2.1.trans (Finset.card_le_card hU)
  have hR : 0≤R := by unfold R bflStripRate; positivity
  have hR' : R≤1 := (div_le_one (by linarith only [hm] : 0<bflStripMass m₀ z.index)).mpr hm.le
  have hMove : B'=B*(1-R)^(t.edges.card-1) := bflRole_noise_barrier_ratio N M γ m₀ ω z.index t h0 hm' hE
  have hNow : S z=σ*X/(C z.index) := by
    unfold S
    rw [bflRole_noiseScore_as_centered s t hs ht c hc a b M γ m₀ z hp,mul_div_assoc]
    rfl
  have hNext (u : Offer) : S (trackingNext T ∅ z u)=σ*Y u/(C (z.index+1)) := by
    let z' : TrackingState := trackingNext T ∅ z u
    have hi : z'.index = z.index+1 := rfl
    have hDensity : 0 < bflNoiseDensity m₀ z'.index := by rw [hi]; exact hp'
    have hScore : bflNoiseScore t s ht hs a b M γ m₀ z' = Y u / C (z.index+1) :=
      bflRole_noiseScore_as_centered s t hs ht c hc a b M γ m₀ z' hDensity
    change σ * bflNoiseScore t s ht hs a b M γ m₀ z' = _
    rw [hScore, mul_div_assoc]
  have hXL : (1-1/(4*(t.edges.card:ℝ)))*B≤σ*X := by
    change (1-1/(4*(t.edges.card:ℝ)))*ω≤S z at hLo
    rw [hNow,le_div_iff₀ hC₀] at hLo
    convert hLo using 1
    unfold B bflStripBarrier C
    ring
  have hXU : σ*X≤B := by
    change S z≤ω at hUp
    rw [hNow,div_le_iff₀ hC₀] at hUp
    simpa only [B,bflStripBarrier,C,mul_assoc] using hUp
  have H := bflRole_moving_normalized_mean P hQ U hCrd.2.2 Y F σ R X B B' t.edges.card
    hσ hR hR' hE hB hB' hMove hXL hXU hTerm hRaw
  have hZ : σ*X/B=S z/ω := by
    rw [hNow]
    have hB0 : B=ω*C z.index := by simp [B,bflStripBarrier,C,mul_assoc]
    rw [hB0]
    ring
  have hZ' (u) : σ*Y u/B'=S (trackingNext T ∅ z u)/ω := by
    rw [hNext]
    have hB0 : B'=ω*C (z.index+1) := by simp [B',bflStripBarrier,C,mul_assoc]
    rw [hB0]
    ring
  simp_rw [hZ,hZ',←sub_div,←Finset.sum_div] at H
  rw [div_div] at H
  have hPC : 0<(P.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hQ
  have hH := (div_le_iff₀ (mul_pos hω hPC)).mp H
  rw [zero_mul] at hH
  have hChoices : ordinaryChoices T z.graph ∅=P := by ext; simp [ordinaryChoices,liveProposals,touches,P]
  rw [hChoices]
  change (∑ u∈P,(S (trackingNext T ∅ z u)-S z))/(P.card:ℝ)≤0
  exact div_nonpos_of_nonpos_of_nonneg hH hPC.le

end JSP960.RemovalTerminalLaw
