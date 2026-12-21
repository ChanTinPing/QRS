module

public import RemovalTerminalLawEarlyTrackingBFLRoleInitialLedger
public import BookPrivateCavityBFLForwardSideRoleDrift
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity BookJointSurvival
open scoped BigOperators

set_option maxHeartbeats 1800000 in
theorem bflRole_initial_proxy_relative (s t : LadderState) (w : List LadderLetter)
    (hs : LadderGood s) (hr : ladderRun (bflRole_initialSeed s) w=some t)
    {N : ℕ} (a b : Fin N) (g : Graph) (f : Fin (s.last+2)→Fin N)
    (hf : f∈ladderLiveRoster (regularRoleProxy s) (regularRoleProxy_good s hs).1 N a b g)
    (dLo dHi cLo cHi B : ℕ) (hB : s.last+2+w.length+1≤B)
    (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi)
    (p η : ℝ) (hp : 0≤p) (hη : 0≤η) (hη' : η≤1)
    (hLd : (1-η)*((N:ℝ)*p)≤((dLo-B:ℕ):ℝ))
    (hLc : (1-η)*((N:ℝ)*p^2)≤((cLo-B:ℕ):ℝ))
    (hUd : (dHi:ℝ)≤(1+η)*((N:ℝ)*p))
    (hUc : (cHi:ℝ)≤(1+η)*((N:ℝ)*p^2)) :
    let ht := (ladderRun_good_count _ _ _ (bflRole_initialSeed_good s hs) hr).1
    let Y := ((fullSideLadderRoster t ht (regularRoleRoots s.last 0)
      (sideRoleChooseRoot (regularRoleProxy s) (regularRoleTargetLabel s.last 0) f) g).card:ℝ)
    let U := bflSuffixScale N p (.one::w)
    |Y-U|≤bflBoxRadius η (w.length+1) U := by
  have hN := bflRole_initial_proxy_fiber_bounds s t w hs hr a b g f hf dLo dHi cLo cHi B hB H
  dsimp only at hN ⊢
  have hL : ((.one::w).map (choiceFactor (dLo-B) (cLo-B))).prod≤_ := hN.1
  have hU : _≤((.one::w).map (choiceFactor dHi cHi)).prod := hN.2
  have Hr := real_choice_interval_product (.one::w) ((N:ℝ)*p) ((N:ℝ)*p^2)
    ((dLo-B:ℕ):ℝ) ((cLo-B:ℕ):ℝ) dHi cHi η hη hη' (by positivity) (by positivity)
    hLd hLc hUd hUc (by positivity) (by positivity)
  rw [real_choice_density_scale,←bflRole_choice_product_cast,←bflRole_choice_product_cast] at Hr
  refine bflRole_abs_recognize_box η (w.length+1) (bflSuffixScale N p (.one::w)) _ hη hη'
    (by unfold bflSuffixScale; positivity) (Hr.1.trans ?_) ?_
  · exact_mod_cast hL
  · refine le_trans ?_ Hr.2
    exact_mod_cast hU

set_option maxHeartbeats 2500000 in
theorem bflRole_inherited_initial_from_host
    (v s t : LadderState) (hv : LadderGood v) (hs : LadderGood s) (ht : LadderGood t)
    (w : List LadderLetter) (c : LadderLetter)
    (hr : ladderRun (bflRole_initialSeed v) w=some s) (hc : ladderStep s c=some t)
    {N : ℕ} (a b : Fin N) (g : Graph) (T : Finset Offer)
    (dLo dHi cLo cHi B : ℕ) (hB : v.last+w.length+4≤B)
    (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi)
    (p η κ r : ℝ) (hp : 0≤p) (hη : 0≤η) (hη' : η≤1) (hr' : 0≤r)
    (hLd : (1-η)*((N:ℝ)*p)≤((dLo-B:ℕ):ℝ))
    (hLc : (1-η)*((N:ℝ)*p^2)≤((cLo-B:ℕ):ℝ))
    (hUd : (dHi:ℝ)≤(1+η)*((N:ℝ)*p))
    (hUc : (cHi:ℝ)≤(1+η)*((N:ℝ)*p^2))
    (hK : ∀ e∈g,|((trackingWedges T g e).card:ℝ)-κ|≤r)
    (hne : (ladderLiveRoster (regularRoleProxy v) (regularRoleProxy_good v hv).1 N a b g).Nonempty) :
    let q := (N:ℝ)*p^c.edgeCount
    let A := (bflRootedCopies (regularRoleProxy v) (regularRoleProxy_good v hv).1 N a b g:ℝ)
    let X := (bflRootedCopies t ht.1 N a b g:ℝ)-q*(bflRootedCopies s hs.1 N a b g:ℝ)
    let δ := bflBoxRadius η ((w++[c]).length+1) (bflSuffixScale N p (.one::(w++[c])))
    let ε := bflBoxRadius η (w.length+1) (bflSuffixScale N p (.one::w))
    |(bflRoleNumerator t ht.1 N a b T g (v.last,v.last+2)-
       q*bflRoleNumerator s hs.1 N a b T g (v.last,v.last+2))-κ*X|
      ≤ A*r*δ+|q| *(A*r*ε)+r*|X| := by
  let P := regularRoleProxy v
  let hP := regularRoleProxy_good v hv
  let J := regularRoleRoots v.last 0
  let σ := regularRoleTargetLabel v.last 0
  let ed : Edge := (v.last,v.last+1)
  have he : ed∈P.edges := Finset.mem_insert_self ..
  have hRt : ladderRun (bflRole_initialSeed v) (w++[c])=some t := by rw [ladderRun_append,hr]; simp [ladderRun,hc]
  have hGt := bflRole_initial_proxy_geometry v t (w++[c]) hv hRt
  have hGs := bflRole_initial_proxy_geometry v s w hv hr
  have hHaz : ∀ f∈ladderLiveRoster P hP.1 N a b g,
      |((trackingWedges T g (canonicalEdge (bflVertex P f ed.1) (bflVertex P f ed.2))).card:ℝ)-κ|≤r :=
    fun f hf => hK _ (((bflRootedCopies_mem_iff P hP.1 N a b g f).mp hf).2.2.2 ed he)
  have hWidth : v.last+2+(w++[c]).length+1≤B := by simp; omega
  have hA f hf := bflRole_initial_proxy_relative v t (w++[c]) hv hRt a b g f hf
    dLo dHi cLo cHi B hWidth H p η hp hη hη' hLd hLc hUd hUc
  have hB' f hf := bflRole_initial_proxy_relative v s w hv hr a b g f hf
    dLo dHi cLo cHi B (by omega) H p η hp hη hη' hLd hLc hUd hUc
  have hδ : 0≤bflBoxRadius η ((w++[c]).length+1) (bflSuffixScale N p (.one::(w++[c]))) := by
    obtain ⟨f,hf⟩ := hne
    exact (abs_nonneg _).trans (hA f hf)
  have hε : 0≤bflBoxRadius η (w.length+1) (bflSuffixScale N p (.one::w)) := by
    obtain ⟨f,hf⟩ := hne
    exact (abs_nonneg _).trans (hB' f hf)
  have H' := physical_side_role_shared_drift P t s hP ht hs J σ hGt hGs a b T g ed he κ
    (bflSuffixScale N p (.one::(w++[c]))) (bflSuffixScale N p (.one::w)) r _ _
    ((N:ℝ)*p^c.edgeCount) hr' hδ hε hne hHaz hA hB'
  have hLabel : (σ ed.1,σ ed.2)=(v.last,v.last+2) := by simp [σ,ed,regularRoleTargetLabel]
  dsimp only at H' ⊢
  rw [hLabel] at H'
  exact H'

end JSP960.RemovalTerminalLaw
