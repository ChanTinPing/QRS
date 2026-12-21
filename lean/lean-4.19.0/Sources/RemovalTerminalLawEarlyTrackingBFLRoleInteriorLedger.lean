module

public import RemovalTerminalLawEarlyTrackingBFLRoleInteriorRelative
public import RemovalTerminalLawEarlyTrackingBFLRoleDirectCancellation
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity
open scoped BigOperators

set_option maxHeartbeats 2200000 in
/-- Concrete inherited-role estimate for every actual chronological base
(including the first-root and adjacent-initial roles). Completion widths
are computed by true degree/codegree products. -/
theorem bflRole_inherited_chronological_from_host
    (v s t : LadderState) (hv : LadderGood v) (hs : LadderGood s) (ht : LadderGood t)
    (w : List LadderLetter) (c : LadderLetter)
    (hr : ladderRun v w=some s) (hc : ladderStep s c=some t)
    {N : ℕ} (a b : Fin N) (g : Graph) (T : Finset Offer) (ed : Edge) (he : ed∈v.edges)
    (dLo dHi cLo cHi B : ℕ) (hB : v.last+w.length+2≤B)
    (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi)
    (p η κ r : ℝ) (hp : 0≤p) (hη : 0≤η) (hη' : η≤1)
    (hLd : (1-η)*((N:ℝ)*p)≤((dLo-B:ℕ):ℝ))
    (hLc : (1-η)*((N:ℝ)*p^2)≤((cLo-B:ℕ):ℝ))
    (hUd : (dHi:ℝ)≤(1+η)*((N:ℝ)*p))
    (hUc : (cHi:ℝ)≤(1+η)*((N:ℝ)*p^2))
    (hK : ∀ e∈g,|((trackingWedges T g e).card:ℝ)-κ|≤r) :
    let q := (N:ℝ)*p^c.edgeCount
    let A := (bflRootedCopies v hv.1 N a b g:ℝ)
    let X := (bflRootedCopies t ht.1 N a b g:ℝ)-q*(bflRootedCopies s hs.1 N a b g:ℝ)
    let δ := bflBoxRadius η (w++[c]).length (bflSuffixScale N p (w++[c]))
    let ε := bflBoxRadius η w.length (bflSuffixScale N p w)
    |(bflRoleNumerator t ht.1 N a b T g ed-q*bflRoleNumerator s hs.1 N a b T g ed)-κ*X|
      ≤ A*r*(δ+|q| *ε) := by
  have hRt : ladderRun v (w++[c])=some t := by rw [ladderRun_append,hr]; simp [ladderRun,hc]
  have hvt : v.last≤t.last := by
    have hL := (ladderRun_good_count v t (w++[c]) hv hRt).2.1
    omega
  have hvs : v.last≤s.last := by
    have hL := (ladderRun_good_count v s w hv hr).2.1
    omega
  have hB' : v.last+(w++[c]).length+1≤B := by simpa [Nat.add_assoc] using hB
  have Ht (f) (hf : f∈liveRootedExtensions (bflEmbeddingRoster v hv.1 N a b) (bflTestEdges v) g) :=
    bflRole_interior_fiber_relative v t (w++[c]) hv hRt a b g f hf
      dLo dHi cLo cHi B hB' H p η hp hη hη' hLd hLc hUd hUc
  have Hs (f) (hf : f∈liveRootedExtensions (bflEmbeddingRoster v hv.1 N a b) (bflTestEdges v) g) :=
    bflRole_interior_fiber_relative v s w hv hr a b g f hf
      dLo dHi cLo cHi B (by omega) H p η hp hη hη' hLd hLc hUd hUc
  dsimp only
  apply bflRole_chronological_direct v t s hv ht hs hvt hvs
    (ladderRun_edges_mono v t _ hRt) (ladderRun_edges_mono v s _ hr)
    N a b T g ed he κ (bflSuffixScale N p w) r _ _ _ hK
  · intro f hf
    have h := Ht f hf
    dsimp only at h
    nth_rw 1 [bflSuffixScale_snoc] at h
    exact h
  · exact Hs

end JSP960.RemovalTerminalLaw
