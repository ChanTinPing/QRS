module

public import RemovalTerminalLawEarlyTrackingBFLRoleHostDrift
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

set_option maxHeartbeats 2000000 in
/-- Actual glued one-step drift at mass density. The admissible edge
role ledger is given by its inherited/terminal estimates, and the
remaining deterministic and inclusion-exclusion error is explicit. -/
theorem bflRole_full_mass_drift
    (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hsub : s.edges⊆t.edges) (N : ℕ) (a b : Fin N)
    (T : Finset Offer) (g : Graph) (hnd : g.Nodup) (hQ : (liveProposals T g).Nonempty)
    (q x : ℝ) (hq : 0≤q) (hx : 0≤x) (h₁ : x≤1) (F E : Edge→ℝ) :
    let W (G : Graph) := (bflRootedCopies t ht.1 N a b G:ℝ)
    let B (G : Graph) := (bflRootedCopies s hs.1 N a b G:ℝ)
    let RT ed := bflRoleNumerator t ht.1 N a b T g ed
    let RS ed := bflRoleNumerator s hs.1 N a b T g ed
    let Q := ((liveProposals T g).card:ℝ)
    let κ := x*Q
    let X := W g-q*B g
    let U := t.edges \ s.edges
    let q' := q*(1-x)^U.card
    let Δ := (∑ u∈liveProposals T g,((W (removeOffer g u)-q'*B (removeOffer g u))-(W g-q*B g)))/Q
    let O := bflRoleOverlap t ht.1 N a b T g-q'*bflRoleOverlap s hs.1 N a b T g
    (∀ ed∈s.edges, |RT ed-q*RS ed-κ*X|≤E ed) →
    (∀ ed∈U, |RT ed-κ*W g-F ed|≤E ed) →
    |Δ+x*(t.edges.card:ℝ)*X+(∑ ed∈U,F ed)/Q|≤
      (∑ ed∈t.edges,E ed)/Q+q*(U.card.choose 2:ℝ)*x^2*B g+
        q*(U.card:ℝ)*x*(∑ ed∈s.edges,RS ed)/Q+|O|/Q := by
  classical
  dsimp only
  intro hS hT
  let W (G : Graph) := (bflRootedCopies t ht.1 N a b G:ℝ)
  let B (G : Graph) := (bflRootedCopies s hs.1 N a b G:ℝ)
  let RS ed := bflRoleNumerator s hs.1 N a b T g ed
  let Q := ((liveProposals T g).card:ℝ)
  let U := t.edges \ s.edges
  let q' := q*(1-x)^U.card
  let O := bflRoleOverlap t ht.1 N a b T g-q'*bflRoleOverlap s hs.1 N a b T g
  let Δ := (∑ u∈liveProposals T g,((W (removeOffer g u)-q'*B (removeOffer g u))-(W g-q*B g)))/Q
  let X := W g-q*B g
  let H := ∑ ed∈s.edges,RS ed
  let D := ((q-q')-(U.card:ℝ)*x*q)*B g+(q'-q)*H/Q+O/Q
  have hQ' : 0<Q := by
    change (0:ℝ)<(liveProposals T g).card
    exact_mod_cast Finset.card_pos.mpr hQ
  have hH : 0≤H := by
    dsimp only [H,RS,bflRoleNumerator]
    positivity
  have hB : 0≤B g := by dsimp only [B]; positivity
  have hs' := bflRole_scale_curvature U.card q x (B g) H O Q hq hx h₁ hB hH hQ'
  have ht' := bflRole_conditional_drift_assembly s t hs ht hsub N a b T g hnd hQ q q'
    (x*Q) F E hS hT
  dsimp only at ht'
  have hA : -(x*Q*(t.edges.card:ℝ)*X+∑ ed∈U,F ed)/Q =
       -x*(t.edges.card:ℝ)*X-(∑ ed∈U,F ed)/Q := by field_simp [hQ'.ne']; ring
  have hC : x*Q*(U.card:ℝ)*q/Q=(U.card:ℝ)*x*q := by field_simp [hQ'.ne']
  change |Δ-(-(x*Q*(t.edges.card:ℝ)*X+∑ ed∈U,F ed)/Q+
       (((q-q')-x*Q*(U.card:ℝ)*q/Q)*B g+(q'-q)*H/Q+O/Q))|≤_ at ht'
  rw [hA,hC] at ht'
  change |Δ+x*(t.edges.card:ℝ)*X+(∑ ed∈U,F ed)/Q|≤_
  rw [show Δ+x*(t.edges.card:ℝ)*X+(∑ ed∈U,F ed)/Q =
       (Δ-(-x*(t.edges.card:ℝ)*X-(∑ ed∈U,F ed)/Q+D))+D by ring]
  refine (abs_add_le _ _).trans (le_trans (add_le_add ht' hs') ?_)
  apply le_of_eq
  dsimp only [Q,U,B,H,O,RS,q']
  ring

end JSP960.RemovalTerminalLaw
