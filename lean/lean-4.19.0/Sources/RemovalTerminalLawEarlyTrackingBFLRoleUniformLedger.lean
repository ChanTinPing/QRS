module

public import RemovalTerminalLawEarlyTrackingBFLRoleActualLedger
public import RemovalTerminalLawEarlyTrackingBFLRoleResidualBudget
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity
open scoped BigOperators

set_option maxHeartbeats 2400000 in
/-- Extension-type proofs may provide each signed terminal comparison
separately. This packages them into the same finite true drift and pays
the explicit overlap and moving-density corrections. -/
theorem bflRole_actual_signed_mean_from_local
    {N : ℕ} (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (c : LadderLetter) (hc : ladderStep s c=some t) (a b : Fin N)
    (M : ℕ) (γ m₀ ω σ K R : ℝ) (T : Finset Offer) (z : TrackingState)
    (h0 : 0<m₀) (hm : 3<bflStripMass m₀ z.index) (hω : 0<ω) (hσ : |σ|=1)
    (hnd : z.graph.Nodup) (hQ : (liveProposals T z.graph).Nonempty)
    (hRows : ∀ ed∈z.graph,((trackingWedges T z.graph ed).card:ℝ)≤K)
    (hLo : (1-1/(4*(t.edges.card:ℝ)))*ω≤σ*bflNoiseScore t s ht hs a b M γ m₀ z)
    (hUp : σ*bflNoiseScore t s ht hs a b M γ m₀ z≤ω) :
    let U := t.edges \ s.edges
    let Q := ((liveProposals T z.graph).card:ℝ)
    let B := bflStripBarrier N M γ m₀ ω t z.index
    let rate := bflStripRate m₀ z.index
    let κ := rate*Q
    let q := bflStripRelativeCount N m₀ c z.index
    let W := (bflRootedCopies t ht.1 N a b z.graph:ℝ)
    let V := (bflRootedCopies s hs.1 N a b z.graph:ℝ)
    let X := W-q*V
    let RT ed := bflRoleNumerator t ht.1 N a b T z.graph ed
    let RS ed := bflRoleNumerator s hs.1 N a b T z.graph ed
    (∀ j∈s.edges,|RT j-q*RS j-κ*X|≤R) →
    (∀ j∈U,∃ F : ℝ,|RT j-κ*W-F|≤R ∧ -(1+(1/64:ℝ))*rate*B*Q/3≤σ*F) →
    ((t.edges.card:ℝ)*R/Q+
      (q*V)*((U.card.choose 2:ℝ)*rate^2+(U.card:ℝ)*(s.edges.card:ℝ)*rate*K/Q)+
      (W*(t.edges.card.choose 2:ℝ)+(q*V)*(s.edges.card.choose 2:ℝ))/Q≤rate*B/64) →
    (∑ u∈ordinaryChoices T z.graph ∅,
      (σ*bflNoiseScore t s ht hs a b M γ m₀ (trackingNext T ∅ z u)-
        σ*bflNoiseScore t s ht hs a b M γ m₀ z))/((ordinaryChoices T z.graph ∅).card:ℝ)≤0 := by
  classical
  dsimp only
  intro hShared hTerm hB
  let U := t.edges \ s.edges
  let F (ed : Edge) : ℝ := if h : ed∈U then Classical.choose (hTerm ed h) else 0
  have hF₁ (ed) (he : ed∈U) :
      |bflRoleNumerator t ht.1 N a b T z.graph ed-
        (bflStripRate m₀ z.index)*((liveProposals T z.graph).card:ℝ)*
          (bflRootedCopies t ht.1 N a b z.graph:ℝ)-F ed|≤R := by
    dsimp [F]
    rw [dite_eq_left he]
    exact (Classical.choose_spec (hTerm ed he)).1
  have hF₂ (ed) (he : ed∈U) :
      -(1+(1/64:ℝ))*(bflStripRate m₀ z.index)*(bflStripBarrier N M γ m₀ ω t z.index)*
        ((liveProposals T z.graph).card:ℝ)/3≤σ*F ed := by
    dsimp [F]
    rw [dite_eq_left he]
    exact (Classical.choose_spec (hTerm ed he)).2
  have hRate : 0≤bflStripRate m₀ z.index :=
    div_nonneg (by norm_num) (by linarith only [hm])
  have hRate' : bflStripRate m₀ z.index≤1 :=
    (div_le_one (by linarith only [hm] : 0<bflStripMass m₀ z.index)).mpr hm.le
  have hp : 0<bflNoiseDensity m₀ z.index := div_pos
    (by have hM : 3<m₀-3*(z.index:ℝ) := hm; linarith only [hM]) h0
  have hq : 0≤bflStripRelativeCount N m₀ c z.index := by unfold bflStripRelativeCount; positivity
  have HR := bflRole_mass_remainder_le s t hs ht N a b T z.graph
    (bflStripRelativeCount N m₀ c z.index) (bflStripRate m₀ z.index) K hq hRate hRate' hQ hRows
  refine bflRole_actual_signed_mean_from_ledger s t hs ht c hc a b M γ m₀ ω σ T z
    h0 hm hω hσ hnd hQ hLo hUp F (fun _ => R) hShared hF₁ hF₂ ?_
  dsimp only at HR ⊢
  simp only [Finset.sum_const,nsmul_eq_mul]
  linarith only [HR,hB]

end JSP960.RemovalTerminalLaw
