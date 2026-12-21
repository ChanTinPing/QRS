module

public import RemovalTerminalLawEarlyTrackingBFLSignedCovariance
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

/-- The signed role cancels against the same chronological-prefix mean.
The two extension errors are charged only through their oscillation. -/
theorem bflRole_cancel_scalar (R S U V A q E F : ℝ)
    (hR : |R-A*U|≤E) (hS : |S-A*V|≤F) :
    |(R-q*S)-A*(U-q*V)|≤E+|q| *F := by
  rw [show (R-q*S)-A*(U-q*V)=(R-A*U)-q*(S-A*V) by ring]
  calc
    _ ≤ |R-A*U|+|q*(S-A*V)| := abs_sub _ _
    _ ≤ _ := by rw [abs_mul]; exact add_le_add hR (mul_le_mul_of_nonneg_left hS (abs_nonneg q))

set_option maxHeartbeats 1400000 in
theorem bflRole_chronological_cancel (s t u : LadderState)
    (hs : LadderGood s) (ht : LadderGood t) (hu : LadderGood u)
    (hst : s.last≤t.last) (hsu : s.last≤u.last)
    (hEt : s.edges⊆t.edges) (hEu : s.edges⊆u.edges)
    (N : ℕ) (a b : Fin N) (T : Finset Offer) (g : Graph) (ed : Edge)
    (he : ed∈s.edges) (x y z r δ ε q : ℝ)
    (hr : 0≤r) (hδ : 0≤δ) (hε : 0≤ε)
    (hne : (liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g).Nonempty)
    (hx : ∀ f∈liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g,
      |((trackingWedges T g (canonicalEdge (bflVertex s f ed.1) (bflVertex s f ed.2))).card:ℝ)-x|≤r)
    (hy : ∀ f∈liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g,
      |bflPrefixFiberCount s t ht hst N a b g f-y|≤δ)
    (hz : ∀ f∈liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g,
      |bflPrefixFiberCount s u hu hsu N a b g f-z|≤ε) :
    let B := (bflRootedCopies s hs.1 N a b g:ℝ)
    let μ := bflRoleNumerator s hs.1 N a b T g ed / B
    |(bflRoleNumerator t ht.1 N a b T g ed-q*bflRoleNumerator u hu.1 N a b T g ed)
      - μ*((bflRootedCopies t ht.1 N a b g:ℝ)-q*(bflRootedCopies u hu.1 N a b g:ℝ))|
      ≤ B*r*δ+|q| *(B*r*ε) := by
  dsimp only
  have ht' := bflRole_covariance_transfer s t hs ht hst hEt N a b T g ed he x y r δ hr hδ hne hx hy
  have hu' := bflRole_covariance_transfer s u hs hu hsu hEu N a b T g ed he x z r ε hr hε hne hx hz
  apply bflRole_cancel_scalar
  · rw [div_mul_eq_mul_div]; exact ht'
  · rw [div_mul_eq_mul_div]; exact hu'

end JSP960.RemovalTerminalLaw
