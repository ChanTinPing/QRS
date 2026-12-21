module

public import RemovalTerminalLawEarlyTrackingBFLRoleScale
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

set_option maxHeartbeats 1600000 in
/-- The chronological, inherited role under the true global codegree
corridor. The extra change of mean costs radius times the signed error,
rather than radius times the full count. -/
theorem bflRole_chronological_host
    (s t u : LadderState) (hs : LadderGood s) (ht : LadderGood t) (hu : LadderGood u)
    (hst : s.last≤t.last) (hsu : s.last≤u.last) (hEt : s.edges⊆t.edges) (hEu : s.edges⊆u.edges)
    (N : ℕ) (a b : Fin N) (T : Finset Offer) (g : Graph) (ed : Edge)
    (he : ed∈s.edges) (κ y z r δ ε q : ℝ)
    (hr : 0≤r) (hδ : 0≤δ) (hε : 0≤ε)
    (hne : (liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g).Nonempty)
    (hx : ∀ e∈g, |((trackingWedges T g e).card:ℝ)-κ|≤r)
    (hy : ∀ f∈liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g,
      |bflPrefixFiberCount s t ht hst N a b g f-y|≤δ)
    (hz : ∀ f∈liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g,
      |bflPrefixFiberCount s u hu hsu N a b g f-z|≤ε) :
    let B := (bflRootedCopies s hs.1 N a b g:ℝ)
    let X := (bflRootedCopies t ht.1 N a b g:ℝ)-q*(bflRootedCopies u hu.1 N a b g:ℝ)
    |(bflRoleNumerator t ht.1 N a b T g ed-q*bflRoleNumerator u hu.1 N a b T g ed)-κ*X|
      ≤ B*r*δ+|q| *(B*r*ε)+r*|X| := by
  classical
  let G := liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g
  let U (f : Fin (s.last+1)→Fin N) :=
    ((trackingWedges T g (canonicalEdge (bflVertex s f ed.1) (bflVertex s f ed.2))).card:ℝ)
  have hU : ∀ f∈G, |U f-κ|≤r := fun f hf =>
    hx _ (((bflRootedCopies_mem_iff s hs.1 N a b g f).mp hf).2.2.2 ed he)
  have H := bflRole_chronological_cancel s t u hs ht hu hst hsu hEt hEu N a b T g ed he
    κ y z r δ ε q hr hδ hε hne hU hy hz
  have hμ := bflRole_mean_in_corridor G hne U κ r hU
  dsimp only at H ⊢
  exact bflRole_replace_mean _ _ _ κ _ r H hμ

end JSP960.RemovalTerminalLaw
