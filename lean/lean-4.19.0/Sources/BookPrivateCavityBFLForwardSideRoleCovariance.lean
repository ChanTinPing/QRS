module

public import BookPrivateCavityBFLForwardRegularRole
public import RemovalTerminalLawEarlyTrackingBFLRoleChronological
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators

set_option maxHeartbeats 1600000 in
/-- Summing actual forward-role fibres reconstructs the full live roster,
not only its approximate expected count. -/
theorem side_role_fiber_sum {N : ℕ} (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (σ : ℕ→ℕ) (hσ : ∀ i≤s.last,σ i≤t.last)
    (hIn : Set.InjOn σ ↑(Finset.range (s.last+1))) (h0 : σ 0=0) (h1 : σ 1=1)
    (I : Finset ℕ) (hI : (Finset.range (s.last+1)).image σ=I)
    (hEdges : s.edges.image (fun e => (σ e.1,σ e.2)) =
      t.edges.filter (fun e => e.1∈I ∧ e.2∈I))
    (a b : Fin N) (g : Graph)
    (r : (Fin (s.last+1)→Fin N)→ℕ→Fin N) (hr : ∀ f i,r f (σ i.val)=f i) :
    (∑ f∈ladderLiveRoster s hs.1 N a b g,
        ((fullSideLadderRoster t ht I (r f) g).card:ℝ)) = (bflRootedCopies t ht.1 N a b g:ℝ) := by
  classical
  let W := ladderLiveRoster t ht.1 N a b g
  let L := ladderLiveRoster s hs.1 N a b g
  let map := sideRoleRestrict (N:=N) s t σ hσ
  have H := Finset.sum_fiberwise_of_maps_to
    (fun u (hu : u∈W) => roleRestrict_mem s t hs ht σ hσ hIn h0 h1 I hEdges a b g u hu)
    (fun _ => (1:ℝ))
  calc
    _ = ∑ f∈L, ∑ _ ∈ W.filter (fun u => map u=f), (1:ℝ) := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [Finset.sum_const,nsmul_eq_mul,mul_one]
      have H := sideRole_fiber_eq_forward s t hs ht σ hσ h0 h1 I hI hEdges a b g f hf (r f) (hr f)
      change (W.filter fun u => map u=f)=fullSideLadderRoster t ht I (r f) g at H
      rw [H]
    _ = (W.card:ℝ) := by
      rw [H,Finset.sum_const,nsmul_eq_mul,mul_one]
    _ = _ := rfl

set_option maxHeartbeats 1800000 in
theorem side_role_covariance_transfer {N : ℕ} (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (σ : ℕ→ℕ) (hσ : ∀ i≤s.last,σ i≤t.last)
    (hIn : Set.InjOn σ ↑(Finset.range (s.last+1))) (h0 : σ 0=0) (h1 : σ 1=1)
    (I : Finset ℕ) (hI : (Finset.range (s.last+1)).image σ=I)
    (hEdges : s.edges.image (fun e => (σ e.1,σ e.2)) =
      t.edges.filter (fun e => e.1∈I ∧ e.2∈I))
    (a b : Fin N) (T : Finset Offer) (g : Graph)
    (ed : Edge) (he : ed∈s.edges) (x₀ y₀ δx δy : ℝ)
    (hδx : 0≤δx) (hδy : 0≤δy)
    (hne : (ladderLiveRoster s hs.1 N a b g).Nonempty)
    (hex : ∀ f∈ladderLiveRoster s hs.1 N a b g,
      |((trackingWedges T g (canonicalEdge (bflVertex s f ed.1) (bflVertex s f ed.2))).card:ℝ)-x₀|≤δx)
    (hey : ∀ f∈ladderLiveRoster s hs.1 N a b g,
      |((fullSideLadderRoster t ht I (sideRoleChooseRoot s σ f) g).card:ℝ)-y₀|≤δy) :
    |bflRoleNumerator t ht.1 N a b T g (σ ed.1,σ ed.2)-
      bflRoleNumerator s hs.1 N a b T g ed*(bflRootedCopies t ht.1 N a b g:ℝ)/
        (bflRootedCopies s hs.1 N a b g:ℝ)|≤
      (bflRootedCopies s hs.1 N a b g:ℝ)*δx*δy := by
  classical
  let r := sideRoleChooseRoot (N:=N) s σ
  have hr := sideRoleChooseRoot_spec (N:=N) s σ hIn
  have hR := side_role_weighted_fiber_exact s t hs ht σ hσ hIn h0 h1 I hI hEdges a b T g r hr ed he
  have hS := side_role_fiber_sum s t hs ht σ hσ hIn h0 h1 I hI hEdges a b g r hr
  rw [hR,←hS]
  exact finite_uniform_covariance_le (ladderLiveRoster s hs.1 N a b g) hne
    (fun f => ((trackingWedges T g (canonicalEdge (bflVertex s f ed.1) (bflVertex s f ed.2))).card:ℝ))
    (fun f => ((fullSideLadderRoster t ht I (r f) g).card:ℝ)) x₀ y₀ δx δy hδx hδy hex hey

set_option maxHeartbeats 1800000 in
/-- Signed shared side roles cancel against one and the same shortened
proxy mean; the two forward counts may have different scales/tails. -/
theorem side_role_signed_shared {N : ℕ} (s t u : LadderState)
    (hs : LadderGood s) (ht : LadderGood t) (hu : LadderGood u)
    (σ : ℕ→ℕ) (hσt : ∀ i≤s.last,σ i≤t.last) (hσu : ∀ i≤s.last,σ i≤u.last)
    (hIn : Set.InjOn σ ↑(Finset.range (s.last+1))) (h0 : σ 0=0) (h1 : σ 1=1)
    (I : Finset ℕ) (hI : (Finset.range (s.last+1)).image σ=I)
    (hEdgesT : s.edges.image (fun e => (σ e.1,σ e.2)) =
      t.edges.filter (fun e => e.1∈I ∧ e.2∈I))
    (hEdgesU : s.edges.image (fun e => (σ e.1,σ e.2)) =
      u.edges.filter (fun e => e.1∈I ∧ e.2∈I))
    (a b : Fin N) (T : Finset Offer) (g : Graph)
    (ed : Edge) (he : ed∈s.edges) (x y z rx ry rz q : ℝ)
    (hx : 0≤rx) (hy : 0≤ry) (hz : 0≤rz)
    (hne : (ladderLiveRoster s hs.1 N a b g).Nonempty)
    (hX : ∀ f∈ladderLiveRoster s hs.1 N a b g,
      |((trackingWedges T g (canonicalEdge (bflVertex s f ed.1) (bflVertex s f ed.2))).card:ℝ)-x|≤rx)
    (hY : ∀ f∈ladderLiveRoster s hs.1 N a b g,
      |((fullSideLadderRoster t ht I (sideRoleChooseRoot s σ f) g).card:ℝ)-y|≤ry)
    (hZ : ∀ f∈ladderLiveRoster s hs.1 N a b g,
      |((fullSideLadderRoster u hu I (sideRoleChooseRoot s σ f) g).card:ℝ)-z|≤rz) :
    let R := (bflRootedCopies s hs.1 N a b g:ℝ)
    let μ := bflRoleNumerator s hs.1 N a b T g ed / R
    let E := (σ ed.1,σ ed.2)
    |(bflRoleNumerator t ht.1 N a b T g E-q*bflRoleNumerator u hu.1 N a b T g E)
      -μ*((bflRootedCopies t ht.1 N a b g:ℝ)-q*(bflRootedCopies u hu.1 N a b g:ℝ))|
      ≤ R*rx*ry+|q| *(R*rx*rz) := by
  dsimp only
  have hT := side_role_covariance_transfer s t hs ht σ hσt hIn h0 h1 I hI hEdgesT a b T g ed he
    x y rx ry hx hy hne hX hY
  have hU := side_role_covariance_transfer s u hs hu σ hσu hIn h0 h1 I hI hEdgesU a b T g ed he
    x z rx rz hx hz hne hX hZ
  apply bflRole_cancel_scalar
  · rw [div_mul_eq_mul_div]
    exact hT
  · rw [div_mul_eq_mul_div]
    exact hU

end JSP960.BookPrivateCavity

