module

public import BookPrivateCavityBFLForwardSideHostBands
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open Filter

set_option maxHeartbeats 2500000 in
/-- Whole BFL side-forward chart on the actual accepted chain, all the way
to the polynomial thin cutoff.  The only probabilistic guard premises
are the real graph's degree and codegree corridors used in (3.1). -/
theorem eventually_side_forward_full {j : ℕ} (F : ForwardSideFan j)
    (I : Finset ℕ) (hI : F.RootCompatible I)
    (s t : LadderState) (w : List LadderLetter) (hs : LadderGood s) (hw : ladderRun s w=some t)
    (hR0 : 0∈I) (hR1 : 1∈I)
    (hCov : I ∪ (Finset.univ : Finset (Fin (j+1))).image F.label = Finset.range (s.last+1))
    (hEdges : forwardCoreTests s I=F.edges)
    (M : ℕ) (hM : 3≤M) (hSz : j+1=M-1)
    {gamma eta k : ℝ} (heta : 0<eta) (hEg : eta<gamma)
    (hEm : eta<1/(2*(M:ℝ))) (hk : 0≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ (root : ℕ→Fin N) (_hR : Set.InjOn root I)
      (T : Finset Offer) (good : ℕ→Graph→Prop) (n : ℕ) (x : TrackingState)
      (m₀ eps κ : ℝ),
    x.index=0 →
    (∀ e : Edge,e.1<e.2 → e.2<N → e∈x.graph) →
    3<m₀-3*(n:ℝ) → 6*(F.edges.card:ℝ)≤m₀-3*(n:ℝ) →
    (N:ℝ)≤m₀-3*(n:ℝ) → 0<κ →
    (N:ℝ)^(2/(M:ℝ))≤κ*(m₀-3*(n:ℝ))^2 →
    0≤eps → eps≤1/2 → eps≤(N:ℝ)^(-gamma) →
    eps*(Real.log m₀-Real.log (m₀-3*(n:ℝ)))≤1 →
    Real.log m₀-Real.log (m₀-3*(n:ℝ))≤Real.log N →
    (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤(m₀-3*(n:ℝ))/m₀ →
    (∀ i G,good i G → G.Nodup ∧ (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧
      G.toFinset.Nonempty ∧ (∀ e∈G,e.1<e.2) ∧ (∀ e∈G,
        (1-eps)*(κ*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
        ((trackingWedges T G e).card:ℝ)≤(1+eps)*(κ*(m₀-3*(i:ℝ))^2))) →
    (∀ face,face∈T ↔ faceVerts face⊆Finset.range N) →
    (∀ i G,i≤n → good i G →
      let p := (m₀-3*(i:ℝ))/m₀;
      let a := (N:ℝ)^(-eta);
      (∀ e∈G,e.1<e.2 ∧ e.2<N) ∧
      (∀ u : Fin N, (1-a/2)*((N:ℝ)*p)≤(degree G u.val:ℝ) ∧
        (degree G u.val:ℝ)≤(1+a/2)*((N:ℝ)*p)) ∧
      (∀ u v : Fin N, u≠v →
        (1-a/2)*((N:ℝ)*p^2)≤((allPairWedges T G (canonicalEdge u.val v.val)).card:ℝ) ∧
        ((allPairWedges T G (canonicalEdge u.val v.val)).card:ℝ)≤(1+a/2)*((N:ℝ)*p^2))) →
    let ht := (ladderRun_good_count _ _ _ hs hw).1;
    let a := (N:ℝ)^(-eta);
    let count (z : TrackingState) := ((fullSideLadderRoster t ht I root z.graph).card:ℝ);
    let S (z : TrackingState) := (N:ℝ)^(j+1+w.length) *
      ((m₀-3*(z.index:ℝ))/m₀)^(F.edges.card+(w.map LadderLetter.edgeCount).sum);
    trackingHit T ∅ (fun z => ¬good z.index z.graph)
      (fun z => z.index≤n ∧ good z.index z.graph ∧
        ¬((1-a)^(w.length+1)*S z≤count z ∧ count z≤(1+a)^(w.length+1)*S z)) n x ≤
    (N:ℝ)^(-k-1)+(n+1:ℝ)*((j+1:ℕ):ℝ)*(N:ℝ)*(N:ℝ)^(-k-4) := by
  let B := s.last+w.length+1
  have hm : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have he : eta<2/(M:ℝ) := hEm.trans_le (by
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by norm_num) hm.le)
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_side_forward_real F I hI M hM hSz heta hEg hEm hk,
    eventually_real_forward_loss M B hM eta he] with N hN hCore hLoss
  intro root hR T good n x m₀ eps κ hx hComplete hm hLarge hmN hκ hD hE hE1 hEB hEP hlog hp hg hT hBands
  dsimp only
  have hm0 : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hN0 : 0<N := by omega
  let a := (N:ℝ)^(-eta)
  have ha : 0≤a := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ha1 : a≤1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  refine (side_forward_stop_transfer F s t w hs hw I hI hR0 hR1 hCov hEdges root T good
    n x m₀ a (by linarith only [hm]) ha ha1 hN0 ?_).trans ?_
  · intro z iz hz
    dsimp only
    let p := (m₀-3*(z.index:ℝ))/m₀
    have hi : (z.index:ℝ)≤n := by exact_mod_cast iz
    have hpp : (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤p :=
      hp.trans (div_le_div_of_nonneg_right (by linarith only [hi]) hm0.le)
    have hp1 : p≤1 := (div_le_one₀ hm0).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) z.index])
    have hp0 : 0≤p := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hpp
    obtain ⟨hLossD,hLossC⟩ := hLoss p hpp hp1
    obtain ⟨hGraph,hDegree,hPair⟩ := hBands _ _ iz hz
    obtain ⟨dl,du,cl,cu,H,hLd,hLc,hUd,hUc⟩ := actual_forward_host_bands _ (hg _ _ hz).1 hGraph
      T hT p a hp0 ha ha1 B hLossD hLossC hDegree hPair
    exact ⟨dl,du,cl,cu,B,le_rfl,H,hLd,hLc,hUd,hUc⟩
  · exact hCore root hR T good n x m₀ eps κ hx hComplete hm hLarge hmN hκ hD hE hE1 hEB hEP hlog hp hg

end JSP960.BookPrivateCavity

