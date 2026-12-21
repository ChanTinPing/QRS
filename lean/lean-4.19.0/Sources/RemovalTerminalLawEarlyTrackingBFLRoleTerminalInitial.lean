module

public import RemovalTerminalLawEarlyTrackingBFLRoleInitialRelative
public import RemovalTerminalLawEarlyTrackingBFLRoleTerminalRecenter
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity BookJointSurvival
open scoped BigOperators

set_option maxHeartbeats 2300000 in
theorem bflRole_terminal_initial_from_host
    (v : LadderState) (hv : LadderGood v)
    {N : ℕ} (a b : Fin N) (g : Graph) (T : Finset Offer)
    (hT : ∀ u,u∈T ↔ faceVerts u⊆Finset.range N) (hg : ∀ e∈g,e.1<e.2)
    (dLo dHi cLo cHi B : ℕ) (hB : v.last+3≤B)
    (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi)
    (p η κ r q : ℝ) (hp : 0≤p) (hη : 0≤η) (hη' : η≤1) (hr' : 0≤r)
    (hLd : (1-η)*((N:ℝ)*p)≤((dLo-B:ℕ):ℝ))
    (hLc : (1-η)*((N:ℝ)*p^2)≤((cLo-B:ℕ):ℝ))
    (hUd : (dHi:ℝ)≤(1+η)*((N:ℝ)*p))
    (hUc : (cHi:ℝ)≤(1+η)*((N:ℝ)*p^2))
    (hK : ∀ e∈g,|((trackingWedges T g e).card:ℝ)-κ|≤r)
    (hne : (ladderLiveRoster (regularRoleProxy v) (regularRoleProxy_good v hv).1 N a b g).Nonempty) :
    let P := regularRoleProxy v
    let A := (bflRootedCopies P (regularRoleProxy_good v hv).1 N a b g:ℝ)
    let t := bflRole_initialSeed v
    let ht := bflRole_initialSeed_good v hv
    let W := (bflRootedCopies t ht.1 N a b g:ℝ)
    let X := W-q*A
    let δ := bflBoxRadius η 1 (bflSuffixScale N p [.one])
    |bflRoleNumerator t ht.1 N a b T g (v.last,v.last+2)-κ*W-(W/A)*X|
      ≤ A*r*δ+(P.last+1:ℝ)*W+W*|κ-q| := by
  classical
  let P := regularRoleProxy v
  let hP := regularRoleProxy_good v hv
  let t := bflRole_initialSeed v
  let ht := bflRole_initialSeed_good v hv
  let J := regularRoleRoots v.last 0
  let σ := regularRoleTargetLabel v.last 0
  let ed : Edge := (v.last,v.last+1)
  let A := (bflRootedCopies P hP.1 N a b g:ℝ)
  let W := (bflRootedCopies t ht.1 N a b g:ℝ)
  have he : ed∈P.edges := Finset.mem_insert_self ..
  have hc : ladderRun t []=some t := rfl
  have G := bflRole_initial_proxy_geometry v t [] hv hc
  have hHaz : ∀ f∈ladderLiveRoster P hP.1 N a b g,
      |((trackingWedges T g (canonicalEdge (bflVertex P f ed.1) (bflVertex P f ed.2))).card:ℝ)-κ|≤r :=
    fun f hf => hK _ (((bflRootedCopies_mem_iff P hP.1 N a b g f).mp hf).2.2.2 ed he)
  have hHaz' : ∀ f∈ladderLiveRoster P hP.1 N a b g,
      |((trackingWedges T g (canonicalEdge (bflVertex P f v.last) (bflVertex P f P.last))).card:ℝ)-κ|≤r := hHaz
  have hY f hf := bflRole_initial_proxy_relative v t [] hv hc a b g f hf
    dLo dHi cLo cHi B (by simp [Nat.add_assoc]; omega) H p η hp hη hη' hLd hLc hUd hUc
  have hδ : 0≤bflBoxRadius η 1 (bflSuffixScale N p [.one]) := by
    obtain ⟨f,hf⟩ := hne
    exact (abs_nonneg _).trans (hY f hf)
  have H' := physical_side_role_terminal_drift P t hP ht J σ G a b T g v.last he hT hg
    κ (bflSuffixScale N p [.one]) r _ hr' hδ hne hHaz' hY
  have hLabel : (σ v.last,σ P.last)=(v.last,v.last+2) := by simp [σ,P,regularRoleProxy,ladderAppend,regularRoleTargetLabel]
  dsimp only at H' ⊢
  rw [hLabel] at H'
  have hA : 0<A := by
    change (0:ℝ)<(ladderLiveRoster P hP.1 N a b g).card
    exact_mod_cast Finset.card_pos.mpr hne
  exact bflRole_feedback_recenter_matched _ W W A κ q _ (by dsimp [W]; positivity) hA H'

end JSP960.RemovalTerminalLaw
