module

public import BookPrivateCavityBFLForwardSideRelative
public import BookPrivateCavityBFLForwardSideConcentrate
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

set_option maxHeartbeats 1500000 in
theorem side_forward_stop_transfer {j N : ℕ} (F : ForwardSideFan j)
    (s t : LadderState) (w : List LadderLetter) (hs : LadderGood s)
    (hw : ladderRun s w=some t) (I : Finset ℕ) (hI : F.RootCompatible I)
    (h0 : 0∈I) (h1 : 1∈I)
    (hCov : I ∪ (Finset.univ : Finset (Fin (j+1))).image F.label = Finset.range (s.last+1))
    (hEdges : forwardCoreTests s I=F.edges)
    (root : ℕ→Fin N) (T : Finset Offer) (good : ℕ→Graph→Prop)
    (n : ℕ) (x : TrackingState) (m₀ a : ℝ)
    (hm : 0<m₀-3*(n:ℝ)) (ha : 0≤a) (ha1 : a≤1)
    (hN : 0<N)
    (hHost : ∀ (z : TrackingState), z.index≤n → good z.index z.graph →
      let p := (m₀-3*(z.index:ℝ))/m₀;
      ∃ dLo dHi cLo cHi B : ℕ,
        s.last+w.length+1≤B ∧ BFLForwardHostBounds (N:=N) z.graph dLo dHi cLo cHi ∧
        (1-a)*((N:ℝ)*p)≤((dLo-B:ℕ):ℝ) ∧ (1-a)*((N:ℝ)*p^2)≤((cLo-B:ℕ):ℝ) ∧
        (dHi:ℝ)≤(1+a)*((N:ℝ)*p) ∧ (cHi:ℝ)≤(1+a)*((N:ℝ)*p^2)) :
    let ht := (ladderRun_good_count _ _ _ hs hw).1;
    let count (z : TrackingState) := ((fullSideLadderRoster t ht I root z.graph).card:ℝ);
    let S (z : TrackingState) := (N:ℝ)^(j+1+w.length) *
      ((m₀-3*(z.index:ℝ))/m₀)^(F.edges.card+(w.map LadderLetter.edgeCount).sum);
    trackingHit T ∅ (fun z => ¬good z.index z.graph)
      (fun z => z.index≤n ∧ good z.index z.graph ∧
        ¬((1-a)^(w.length+1)*S z≤count z ∧ count z≤(1+a)^(w.length+1)*S z)) n x ≤
    trackingHit T ∅ (fun z => ¬good z.index z.graph)
      (fun z => z.index≤n ∧ a≤|rootedExtCount (sideFullRoster F I root)
         (sideImageTests F root) z.graph/sidePhysicalScale N j F.edges.card m₀ n z.index - 1|) n x := by
  classical
  dsimp only
  apply trackingHit_mono
  intro z hz
  obtain ⟨hzN,hzGood,hFail⟩ := hz
  refine ⟨hzN,?_⟩
  by_contra! hErr
  let p := (m₀-3*(z.index:ℝ))/m₀
  have hm0 : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp : 0<p := by
    have hi : (z.index:ℝ)≤n := by exact_mod_cast hzN
    exact div_pos (by linarith only [hi,hm]) hm0
  let S := (N:ℝ)^(j+1)*p^F.edges.card
  let A := rootedExtCount (sideFullRoster F I root) (sideImageTests F root) z.graph
  have hS : 0<S := by dsimp [S]; positivity
  have hEq : sidePhysicalScale N j F.edges.card m₀ n z.index=S := by
    rw [sidePhysicalScale,min_eq_left hzN]
  rw [hEq] at hErr
  change |A/S-1|<a at hErr
  obtain ⟨hLower,hUpper⟩ := abs_lt.mp hErr
  have hA : (1-a)*S≤A ∧ A≤(1+a)*S := by
    constructor
    · exact (le_div_iff₀ hS).mp (by linarith only [hLower])
    · exact (div_le_iff₀ hS).mp (by linarith only [hUpper])
  obtain ⟨dLo,dHi,cLo,cHi,B,hB,H,hlD,hlC,huD,huC⟩ := hHost z hzN hzGood
  exact hFail (bfl_side_forward_actual_relative F s t w hs hw I hI h0 h1 hCov hEdges
    root z.graph dLo dHi cLo cHi B hB H p a hp.le ha ha1 hlD hlC huD huC hA)

end JSP960.BookPrivateCavity

