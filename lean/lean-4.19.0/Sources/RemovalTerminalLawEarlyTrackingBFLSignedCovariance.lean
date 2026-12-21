module

public import RemovalTerminalLawEarlyTrackingBFLSignedRoles
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

noncomputable def bflPrefixFiberCount (s t : LadderState) (ht : LadderGood t)
    (hl : s.last≤t.last) (N : ℕ) (a b : Fin N) (g : Graph)
    (f : Fin (s.last+1)→Fin N) : ℝ := by
  classical
  exact (((liveRootedExtensions (bflEmbeddingRoster t ht.1 N a b) (bflTestEdges t) g).filter
    fun v => bflRestrict s t hl v=f).card:ℝ)

theorem bflRole_prefix_fiber_exact (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hl : s.last≤t.last) (hsub : s.edges⊆t.edges) (N : ℕ) (a b : Fin N)
    (T : Finset Offer) (g : Graph) (ed : Edge) (he : ed∈s.edges) :
    let B := liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g
    let X (f : Fin (s.last+1)→Fin N) := ((trackingWedges T g (canonicalEdge (bflVertex s f ed.1) (bflVertex s f ed.2))).card:ℝ)
    bflRoleNumerator t ht.1 N a b T g ed =
      ∑ f∈B,X f*bflPrefixFiberCount s t ht hl N a b g f := by
  classical
  let X (f : Fin (s.last+1)→Fin N) := ((trackingWedges T g (canonicalEdge (bflVertex s f ed.1) (bflVertex s f ed.2))).card:ℝ)
  have H := bflPrefixWeightedFiber s t hs ht hl hsub N a b g X 0
  dsimp only at H
  simp only [zero_mul,sub_zero] at H
  unfold bflRoleNumerator
  calc
    _ = ∑ f∈liveRootedExtensions (bflEmbeddingRoster t ht.1 N a b) (bflTestEdges t) g,
        X (bflRestrict s t hl f) := by
      apply Finset.sum_congr rfl
      intro f _
      have h₁ := (hs.2.1 ed he).1.le.trans (hs.2.1 ed he).2
      have h₂ := (hs.2.1 ed he).2
      dsimp [X]
      rw [bflVertex_restrict_eq s t hl f ed.1 h₁,bflVertex_restrict_eq s t hl f ed.2 h₂]
    _ = _ := by
      rw [H]
      apply Finset.sum_congr rfl
      intro f _
      unfold bflPrefixFiberCount
      ring

theorem bflPrefixFiber_sum (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hl : s.last≤t.last) (hsub : s.edges⊆t.edges) (N : ℕ) (a b : Fin N) (g : Graph) :
    (∑ f∈liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g,
      bflPrefixFiberCount s t ht hl N a b g f) = (bflRootedCopies t ht.1 N a b g:ℝ) := by
  classical
  have H := bflPrefixWeightedFiber s t hs ht hl hsub N a b g (fun _ => 1) 0
  dsimp only at H
  simp only [zero_mul,sub_zero,mul_one,Finset.sum_const,nsmul_eq_mul,mul_one] at H
  exact H.symm

set_option maxHeartbeats 800000 in
theorem bflRole_covariance_transfer (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hl : s.last≤t.last) (hsub : s.edges⊆t.edges) (N : ℕ) (a b : Fin N)
    (T : Finset Offer) (g : Graph) (ed : Edge) (he : ed∈s.edges)
    (x₀ y₀ δx δy : ℝ) (hδx : 0≤δx) (hδy : 0≤δy)
    (hne : (liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g).Nonempty)
    (hex : ∀ f∈liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g,
      |((trackingWedges T g (canonicalEdge (bflVertex s f ed.1) (bflVertex s f ed.2))).card:ℝ)-x₀|≤δx)
    (hey : ∀ f∈liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g,
      |bflPrefixFiberCount s t ht hl N a b g f-y₀|≤δy) :
    |bflRoleNumerator t ht.1 N a b T g ed-
      bflRoleNumerator s hs.1 N a b T g ed*(bflRootedCopies t ht.1 N a b g:ℝ)/
        (bflRootedCopies s hs.1 N a b g:ℝ)|≤
      (bflRootedCopies s hs.1 N a b g:ℝ)*δx*δy := by
  classical
  let B := liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g
  let X (f : Fin (s.last+1)→Fin N) := ((trackingWedges T g (canonicalEdge (bflVertex s f ed.1) (bflVertex s f ed.2))).card:ℝ)
  let Y := bflPrefixFiberCount s t ht hl N a b g
  rw [bflRole_prefix_fiber_exact s t hs ht hl hsub N a b T g ed he]
  dsimp only
  have H := finite_uniform_covariance_le B hne X Y x₀ y₀ δx δy hδx hδy hex hey
  change |_-(∑ f∈B,X f)*(∑ f∈B,Y f)/(B.card:ℝ)|≤(B.card:ℝ)*δx*δy at H
  rw [show ∑ f∈B,Y f=(bflRootedCopies t ht.1 N a b g:ℝ) from
    bflPrefixFiber_sum s t hs ht hl hsub N a b g] at H
  exact H

end JSP960.RemovalTerminalLaw
